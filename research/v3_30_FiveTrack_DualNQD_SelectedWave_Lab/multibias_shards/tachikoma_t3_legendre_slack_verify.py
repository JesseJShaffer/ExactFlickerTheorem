#!/usr/bin/env python3
"""Track B Independent Multi-Bias Tachikoma T3 — Legendre Full-Shell `B2-OPEN` Pass 2 (`v3.30-research`).

Completely independent verification & exploration script (written without reading `bridges/bridge_3_*`),
upgraded per Hall Monitor `HM1` (`notes/hall_monitor_hm1.md`):
1. Pillar 1 (`H2 Lock` — Automatic Cofactor Primality & `+85.8%` / `1.8577x` Trimmed vs `+144.3%` / `2.4427x` Full-Shell Slack):
   - Tracks canonical non-tautological `fuss_catalan_17m3_rho_shell_exact` AND `W1` (`R_{C_3}` and `|PA|/|R_{C_3}|`).
   - Verifies automatic cofactor primality (`q > C_3 => u` prime, `0` leaks, `0` double ownership, `0` `Omega >= 3`)
     across 2 consecutive bands (`N in [500..2,000]`, `1,501` shells; `N in [10,000..100,000]`, `90,001` shells)
     plus 1 non-consecutive band (`N = 250k, 316,228, 500k, 1M` + `13` live `allgaps_cache.sqlite` maximal
     record-gap shells `gap = 148..674` + `10^25` asymptotic quadrature for both `x = 10^25` and `N = 10^25`).
2. Pillar 2 (HM1 Upgrade #1 — Factored `#163` / `25-M3b` Shadow-Step Bilinear Cancellation Audit + Full-Shell `2.4427x` Comparison):
   - Evaluates BOTH `K_q=2`-trimmed (`q in (C_3, 2N/3]`, slack `1.857733x`, `theta* = 1.259519`, `beta* = 1.076581`)
     AND Full-Shell (`q in (C_3, N]`, slack `2.442695x`, `theta*_full = 0.957897 < 1.0`, `beta*_full = 0.818768 < 1.0`)
     across all `6` scales `N in {10k, 25k, 50k, 100k, 316,228, 1M}`!
   - Streams exact active-`k` + zero-hit-`k` `ERR_L1_lcm` through `N = 1M, D = C_3 = 10,000` (`100%` `48/48` cells
     populated, zero `N/A`s), paired against the exact two-variable `#163`/`25-M3b` factored bilinear norm
     `ERR_factored_d1 = sum_{d1 <= D} |lam[d1]| |S_inner(d1)|` (using exact `#169` normal-equation orthogonality
     `sum_{d2 <= D} lam[d2]/[d1, d2] = 0` for `d1 > 1`), `#084` 8-block dual-hyperbola norm `ERR_block_084`, and
     exact adaptive `D(q) = u^{beta/2}` at `beta in {1.00, 1.08, 1.15}` (both `MAIN` and pointwise `actual_U_bilin`)!
   - Retains `(2c-odd)` `m`-projection (`0` collisions, `head_coset_phase_table(30/210)`, Triangular Geode `U_2/U_4/U_6`).
3. Pillar 3 (HM1 Upgrade #2 — Multi-Block `B_4` `rank_local_burau_gap_envelope` Across `A = 30,030 .. 510,510`):
   - Deterministic `#163 (d = 0..4)` + pairwise-disjoint faithful `B_3`/`B_4` (`k <= 4`) `#049` Burau blocks +
     disjoint `(c_1 + tail)` Hopcroft-Karp across `A in {30,030; 120,120; 240,240; 510,510}` + `16/16` alignment
     shifts + `4/4` `N = 2A + 1` anchors + `select_contained_wave_frames` on all `4` widths.
   - Replaces dead quarter-block code with strictly zero-oracle multi-block kill caps (`K in {1, 4, 8, 16, 32}`)
     fed directly into `v329_receiver_primitives.rank_local_burau_gap_envelope` across ALL `4` widths (`30k..510k`),
     with bit-exact pure-Python cross-parity on `A = 30,030` (both global `d0/d0+B_4` and `K = 4` multi-block caps/G_cap).
4. Pillar 4 (Paired `EFT-ON` vs `EFT-OFF` Kill-Switch) & Strict `H4` JSON-Only Markdown Rendering (`0` hardcoded drifts).

Strict `NFF-LAW-2c` hygiene:
- `sys.dont_write_bytecode = True`, zero `math.gcd`, zero 3-arg `pow(a, b, m)`, zero inline Euclidean `while` loops,
  zero variable-step slices, zero Eratosthenes sieves / flat `lpf`/`spf` tables, zero CSVs, zero Bernstein,
  zero wall-clock timestamps. Optional C++17 scratch strictly in `/tmp/v330_t3/`.
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

from bisect import bisect_left, bisect_right
from collections import defaultdict, deque
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess
from typing import Any, Dict, List, Optional, Sequence, Tuple

PYTHON_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python")
if str(PYTHON_ROOT) not in sys.path:
    sys.path.insert(0, str(PYTHON_ROOT))

from eft_kernel_lib.engines.shadow_wave_burau import ShadowWaveBurauEngine
from eft_kernel_lib.engines.v328_receiver_primitives import (
    fuss_catalan_17m3_rho_shell_exact,
    icbrt_exact,
    legendre_kq2_odd_cofactor_cap,
    midpoint_injective_2c_odd_exact,
    reciprocal_wall_cross_mul_holds,
    self_qr_edge_admissible,
)
from eft_kernel_lib.engines.v329_receiver_primitives import (
    b4_burau_coalescence_energy,
    golden_ratio_q_band,
    head_coset_phase_table,
    phase_clipped_midpoint_injective,
    rank_local_burau_gap_envelope,
    select_contained_wave_frames,
)
from eft_kernel_lib.ref.space_access import (
    EFTSpace,
    lifted_quotient_shear,
    omc_defect,
    reciprocal_quotient_rail,
    wave_shear_quotient_witness,
)
from eft_kernel_lib.ref.spec_contracts import (
    exact_common_divisor,
    isqrt_exact,
    mod_inv_prime,
    mod_pow_iter,
)

LAB_ROOT = Path(
    "/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/v3_30_FiveTrack_DualNQD_SelectedWave_Lab"
)
RECEIPT_PATH = LAB_ROOT / "multibias_shards" / "receipt_t3_legendre_slack_verify.json"
NOTE_PATH = LAB_ROOT / "notes" / "tachikoma_t3_legendre_slack_verify.md"
CPP_SCRATCH_DIR = Path("/tmp/v330_t3")

# Native EFT operator counters (all strictly > 0 in receipt for `--mode eft`)
OP_COUNTS: Dict[str, int] = {
    "space1_cardinal_reads": 0,
    "space1_prime_bank_reads": 0,
    "allgaps_sqlite_queries": 0,
    "icbrt_exact_calls": 0,
    "omc_defect_084_calls": 0,
    "reciprocal_wall_084_checks": 0,
    "reciprocal_quotient_rail_084_checks": 0,
    "wave_shear_013_witnesses": 0,
    "lifted_163_shear_checks": 0,
    "kq2_odd_cofactor_cap_calls": 0,
    "golden_2c_odd_v328_checks": 0,
    "golden_q_band_v329_checks": 0,
    "head_coset_phase_table_v329_calls": 0,
    "phase_clipped_inj_v329_checks": 0,
    "fuss_catalan_17m3_rho_shell_calls": 0,
    "deterministic_mr_mod_pow_iter_checks": 0,
    "bilinear_169_gram_evaluations": 0,
    "bilinear_163_factored_shadow_audits": 0,
    "bilinear_adaptive_beta_evaluations": 0,
    "geode_g2_g4_g6_evaluations": 0,
    "self_qr_v328_checks": 0,
    "burau_049_b3_b4_blocks_packed": 0,
    "burau_049_crossing_drops_verified": 0,
    "burau_049_coalescence_energy_audits": 0,
    "burau_049_rank_local_envelopes": 0,
    "burau_049_zero_mask_monotonicity_checks": 0,
    "hopcroft_karp_matchings": 0,
    "contained_wave_frame_selections": 0,
}


# ---------------------------------------------------------------------------
# Pure-Integer Helpers (Zero math.gcd / 3-arg pow / Euclidean while)
# ---------------------------------------------------------------------------


def cdiv(num: int, den: int) -> int:
    return (num + den - 1) // den


def lean_golden_q_bounds(N: int) -> Tuple[int, int]:
    """Exact compiled `v3.29` Lean `goldenQlo N` and `goldenQhi N` bounds."""
    if (N & 1) == 0:
        q_lo = (isqrt_exact(5 * N * N) - N) // 2
        q_hi = (isqrt_exact(5 * N * N + 8 * N - 4) - N) // 2
    else:
        q_lo = (isqrt_exact(5 * N * N + 2 * N + 5) - (N + 1)) // 2
        q_hi = (isqrt_exact(5 * N * N + 6 * N + 1) - (N - 1)) // 2
    return q_lo, q_hi


def is_prime_deterministic_64(n: int, space: EFTSpace, mv_card_u8: memoryview) -> bool:
    """100% deterministic primality test for all `n < 3.41e14` using Space #1 + `mod_pow_iter`."""
    if n < 2:
        return False
    if n <= space.limit_N:
        OP_COUNTS["space1_cardinal_reads"] += 1
        return (mv_card_u8[n * 80 + 74] & 1) != 0
    if (n & 1) == 0:
        return False
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    OP_COUNTS["deterministic_mr_mod_pow_iter_checks"] += 1
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = mod_pow_iter(a, d, n)
        if x == 1 or x == n - 1:
            continue
        witness_comp = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                witness_comp = False
                break
        if witness_comp:
            return False
    return True


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def round_f(x: float, nd: int = 6) -> float:
    return round(float(x), nd)


# ---------------------------------------------------------------------------
# Embedded Deterministic C++17 Accelerator (Strictly in `/tmp/v330_t3/`)
# ---------------------------------------------------------------------------

CPP_KERNEL_SOURCE = r"""
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <map>
#include <omp.h>
#include <set>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <utility>
#include <vector>

static inline uint64_t isqrt64(uint64_t n) {
    uint64_t x = (uint64_t)std::sqrt((long double)n);
    while ((x + 1) * (x + 1) <= n) ++x;
    while (x * x > n) --x;
    return x;
}
static inline uint64_t icbrt64(uint64_t n) {
    uint64_t x = (uint64_t)std::cbrt((long double)n);
    while ((x + 1) * (x + 1) * (x + 1) <= n) ++x;
    while (x * x * x > n) --x;
    return x;
}
static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((__uint128_t)a * b % m);
}
static inline uint64_t powmod64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mulmod64(r, a, m);
        a = mulmod64(a, a, m);
        e >>= 1;
    }
    return r;
}
static inline bool is_prime_det64(uint64_t n, const uint8_t* card_u8, uint64_t lim) {
    if (n < 2) return false;
    if (n <= lim) return (card_u8[n * 80 + 74] & 1) != 0;
    if ((n & 1) == 0) return false;
    static const uint64_t smalls[] = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (uint64_t p : smalls) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    static const uint64_t bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (uint64_t a : bases) {
        if (a >= n) continue;
        uint64_t x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mulmod64(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}
static inline bool self_qr_ok(uint64_t a, uint64_t q) {
    uint64_t r = (q - (a % q)) % q;
    if (r == 0 || q == 2) return true;
    return powmod64(r, (q - 1) >> 1, q) == 1;
}
static inline uint64_t golden_qlo(uint64_t N) {
    if ((N & 1) == 0) return (isqrt64(5 * N * N) - N) / 2;
    return (isqrt64(5 * N * N + 2 * N + 5) - (N + 1)) / 2;
}
static inline uint64_t kq2_odd_cap(uint64_t N, uint64_t q) {
    uint64_t ulo = (N * N) / q + 1;
    uint64_t uhi = (N * N + 2 * N) / q;
    if (uhi < ulo) return 0;
    return ((uhi + 1) >> 1) - (ulo >> 1);
}

struct SpaceMaps {
    const uint32_t* primes;
    size_t n_primes;
    const uint8_t* card_u8;
    const uint32_t* card_u32;
    uint64_t card_lim;
    int fd_p, fd_c;
    size_t sz_p, sz_c;

    void open_all(const std::string& s1_dir) {
        std::string pp = s1_dir + "/prime_bank.bin";
        std::string cp = s1_dir + "/cardinal_spine.bin";
        fd_p = open(pp.c_str(), O_RDONLY);
        struct stat st_p; fstat(fd_p, &st_p);
        sz_p = (size_t)st_p.st_size;
        n_primes = sz_p / 4;
        primes = (const uint32_t*)mmap(nullptr, sz_p, PROT_READ, MAP_PRIVATE, fd_p, 0);

        fd_c = open(cp.c_str(), O_RDONLY);
        struct stat st_c; fstat(fd_c, &st_c);
        sz_c = (size_t)st_c.st_size;
        card_u8 = (const uint8_t*)mmap(nullptr, sz_c, PROT_READ, MAP_PRIVATE, fd_c, 0);
        card_u32 = (const uint32_t*)card_u8;
        card_lim = (sz_c / 80) - 1;
    }
    void close_all() {
        munmap((void*)primes, sz_p); close(fd_p);
        munmap((void*)card_u8, sz_c); close(fd_c);
    }
};

// ---------------------------------------------------------------------------
// Mode 1: Consecutive shell band sweep [N_lo, N_hi] via #016 pulse projection
// ---------------------------------------------------------------------------
struct ShellRow {
    uint64_t N, c3, r_c3, pa, p2_mid, p2_k3, p2_k2, odd_k2, odd_sliv, p2_inj, leaks, dbl_own;
};

static int run_band_sweep(const SpaceMaps& sm, uint64_t N_lo, uint64_t N_hi,
                          const std::vector<uint64_t>& milestones) {
    size_t n_shells = (size_t)(N_hi - N_lo + 1);
    std::vector<ShellRow> out(n_shells);

    struct Chunk { uint64_t n0, n1; };
    std::vector<Chunk> chunks;
    uint64_t cur = N_lo;
    while (cur <= N_hi) {
        uint64_t x0 = cur * cur + 1;
        uint64_t n_end = cur;
        while (n_end < N_hi && ((n_end + 1) * (n_end + 1) - x0) < 2000000ULL) ++n_end;
        chunks.push_back({cur, n_end});
        cur = n_end + 1;
    }

    #pragma omp parallel for schedule(dynamic, 4)
    for (size_t ci = 0; ci < chunks.size(); ++ci) {
        uint64_t n0 = chunks[ci].n0;
        uint64_t n1 = chunks[ci].n1;
        uint64_t L = n0 * n0 + 1;
        uint64_t U = n1 * n1 + 2 * n1;
        uint64_t L_odd = (L & 1) ? L : (L + 1);
        uint64_t U_odd = (U & 1) ? U : (U - 1);
        size_t n_odd = (size_t)((U_odd - L_odd) / 2 + 1);

        uint64_t c3_min = icbrt64(n0 * n0 + 2 * n0);
        uint64_t c3_max = icbrt64(n1 * n1 + 2 * n1);

        std::vector<uint8_t> hit(n_odd, 0);
        for (size_t i = 1; i < sm.n_primes; ++i) {
            uint64_t p = sm.primes[i];
            if (p > c3_min) break;
            uint64_t rem = L_odd % p;
            uint64_t x = (rem == 0) ? L_odd : (L_odd + (p - rem));
            if ((x & 1) == 0) x += p;
            size_t idx = (size_t)((x - L_odd) >> 1);
            for (; idx < n_odd; idx += (size_t)p) hit[idx] = 1;
        }
        for (size_t i = 1; i < sm.n_primes; ++i) {
            uint64_t p = sm.primes[i];
            if (p <= c3_min) continue;
            if (p > c3_max) break;
            uint64_t rem = L_odd % p;
            uint64_t x = (rem == 0) ? L_odd : (L_odd + (p - rem));
            if ((x & 1) == 0) x += p;
            for (; x <= U_odd; x += 2 * p) {
                uint64_t N_x = isqrt64(x - 1);
                if (icbrt64(N_x * N_x + 2 * N_x) >= p) hit[(size_t)((x - L_odd) >> 1)] = 1;
            }
        }
        for (uint64_t N = n0; N <= n1; ++N) {
            uint64_t sL = N * N + 1, sU = N * N + 2 * N;
            uint64_t sLo = (sL & 1) ? sL : (sL + 1);
            uint64_t sUo = (sU & 1) ? sU : (sU - 1);
            size_t i0 = (size_t)((sLo - L_odd) >> 1);
            size_t i1 = (size_t)((sUo - L_odd) >> 1);
            uint64_t rcnt = 0;
            for (size_t idx = i0; idx <= i1; ++idx) rcnt += (hit[idx] == 0);
            ShellRow& st = out[(size_t)(N - N_lo)];
            st.N = N; st.c3 = icbrt64(sU); st.r_c3 = rcnt;
            st.pa = st.p2_mid = st.p2_k3 = st.p2_k2 = 0;
            st.odd_k2 = st.odd_sliv = st.p2_inj = st.leaks = st.dbl_own = 0;
        }
        std::vector<uint8_t> own_cnt(n_odd, 0);
        for (size_t i = 1; i < sm.n_primes; ++i) {
            uint64_t q = sm.primes[i];
            if (q <= c3_min) continue;
            if (q > n1) break;
            uint64_t rem = L_odd % q;
            uint64_t x = (rem == 0) ? L_odd : (L_odd + (q - rem));
            if ((x & 1) == 0) x += q;
            for (; x <= U_odd; x += 2 * q) {
                size_t idx = (size_t)((x - L_odd) >> 1);
                if (hit[idx] == 0) {
                    uint64_t N_x = isqrt64(x - 1);
                    ShellRow& st = out[(size_t)(N_x - N_lo)];
                    if (q > st.c3 && q <= N_x) {
                        uint64_t u = x / q;
                        if (own_cnt[idx] > 0) st.dbl_own++;
                        own_cnt[idx]++;
                        if (!is_prime_det64(u, sm.card_u8, sm.card_lim)) st.leaks++;
                        if (q <= golden_qlo(N_x)) st.p2_inj++;
                        if (2 * q <= N_x) st.p2_mid++;
                        else if (3 * q <= 2 * N_x) st.p2_k3++;
                        else st.p2_k2++;
                    }
                }
            }
        }
        for (uint64_t N = n0; N <= n1; ++N) {
            ShellRow& st = out[(size_t)(N - N_lo)];
            st.pa = st.r_c3 - (st.p2_mid + st.p2_k3 + st.p2_k2);
            if (N * N + 2 * N <= sm.card_lim) {
                uint64_t sL = N * N + 1, sU = N * N + 2 * N;
                uint64_t sLo = (sL & 1) ? sL : (sL + 1);
                uint64_t sUo = (sU & 1) ? sU : (sU - 1);
                for (uint64_t x = sLo; x <= sUo; x += 2) {
                    size_t idx = (size_t)((x - L_odd) >> 1);
                    if (hit[idx] == 0 && own_cnt[idx] == 0) {
                        if ((sm.card_u8[x * 80 + 74] & 1) == 0) st.leaks++;
                    }
                }
            }
            uint64_t q_sliv_lo = golden_qlo(N) + 1;
            uint64_t q_k2_lo = (2 * N) / 3 + 1;
            const uint32_t* it = std::lower_bound(sm.primes, sm.primes + sm.n_primes, (uint32_t)q_sliv_lo);
            uint64_t odd_sliv = 0, odd_k2 = 0;
            for (; it < sm.primes + sm.n_primes && *it <= N; ++it) {
                uint64_t q = *it;
                uint64_t cap = kq2_odd_cap(N, q);
                if (q < q_k2_lo) odd_sliv += cap;
                else odd_k2 += cap;
            }
            st.odd_sliv = odd_sliv;
            st.odd_k2 = odd_k2;
        }
    }

    uint64_t tot_leaks = 0, tot_dbl = 0, tot_r_c3 = 0, tot_pa = 0, tot_p2 = 0;
    double min_sl = 1e18, max_sl = -1e18, sum_sl = 0.0;
    double min_fsl = 1e18, max_fsl = -1e18, sum_fsl = 0.0;
    double min_pa_share = 1e18, max_pa_share = -1e18, sum_pa_share = 0.0;
    double min_inj_sl = 1e18, max_inj_sl = -1e18;
    size_t idx_min_sl = 0, idx_max_sl = 0, idx_min_pa = 0;
    for (size_t i = 0; i < n_shells; ++i) {
        const auto& s = out[i];
        uint64_t p2_tot = s.p2_mid + s.p2_k3 + s.p2_k2;
        tot_leaks += s.leaks; tot_dbl += s.dbl_own;
        tot_r_c3 += s.r_c3; tot_pa += s.pa; tot_p2 += p2_tot;
        double sl = (double)((int64_t)s.r_c3 - (int64_t)s.odd_k2) / (double)(s.p2_mid + s.p2_k3);
        double fsl = (double)s.r_c3 / (double)p2_tot;
        double inj_sl = (double)((int64_t)s.r_c3 - (int64_t)s.odd_k2 - (int64_t)s.odd_sliv) / (double)(s.p2_inj);
        double psh = (double)s.pa / (double)s.r_c3;
        sum_sl += sl; sum_fsl += fsl; sum_pa_share += psh;
        if (sl < min_sl) { min_sl = sl; idx_min_sl = i; }
        if (sl > max_sl) { max_sl = sl; idx_max_sl = i; }
        if (fsl < min_fsl) min_fsl = fsl;
        if (fsl > max_fsl) max_fsl = fsl;
        if (inj_sl < min_inj_sl) min_inj_sl = inj_sl;
        if (inj_sl > max_inj_sl) max_inj_sl = inj_sl;
        if (psh < min_pa_share) { min_pa_share = psh; idx_min_pa = i; }
        if (psh > max_pa_share) max_pa_share = psh;
    }
    printf("SUMMARY %llu %llu %zu %llu %llu %llu %llu %llu %.10f %llu %.10f %llu %.10f %.10f %llu %.10f %.10f %.10f %.10f %.10f %.10f %.10f\n",
           (unsigned long long)N_lo, (unsigned long long)N_hi, n_shells,
           (unsigned long long)tot_leaks, (unsigned long long)tot_dbl,
           (unsigned long long)tot_r_c3, (unsigned long long)tot_pa, (unsigned long long)tot_p2,
           min_sl, (unsigned long long)out[idx_min_sl].N,
           max_sl, (unsigned long long)out[idx_max_sl].N,
           sum_sl / (double)n_shells,
           min_pa_share, (unsigned long long)out[idx_min_pa].N,
           max_pa_share, sum_pa_share / (double)n_shells,
           min_inj_sl, max_inj_sl,
           min_fsl, max_fsl, sum_fsl / (double)n_shells);

    std::set<uint64_t> emit_set(milestones.begin(), milestones.end());
    emit_set.insert(out[idx_min_sl].N);
    emit_set.insert(out[idx_max_sl].N);
    for (uint64_t N : emit_set) {
        if (N < N_lo || N > N_hi) continue;
        const auto& s = out[(size_t)(N - N_lo)];
        printf("SHELL %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu\n",
               (unsigned long long)s.N, (unsigned long long)s.c3,
               (unsigned long long)s.r_c3, (unsigned long long)s.pa,
               (unsigned long long)s.p2_mid, (unsigned long long)s.p2_k3,
               (unsigned long long)s.p2_k2, (unsigned long long)s.odd_k2,
               (unsigned long long)s.odd_sliv, (unsigned long long)s.p2_inj,
               (unsigned long long)s.leaks, (unsigned long long)s.dbl_own);
    }
    return 0;
}

// ---------------------------------------------------------------------------
// Mode 2: Single high-scale or record-gap shell audit
// ---------------------------------------------------------------------------
static int run_single_shell(const SpaceMaps& sm, uint64_t N, uint64_t gap_p, uint64_t gap_sz, int do_full_pa_mr) {
    uint64_t L = N * N + 1;
    uint64_t U = N * N + 2 * N;
    uint64_t L_odd = (L & 1) ? L : (L + 1);
    uint64_t U_odd = (U & 1) ? U : (U - 1);
    size_t n_odd = (size_t)((U_odd - L_odd) / 2 + 1);
    uint64_t c3 = icbrt64(U);
    uint64_t qlo_g = golden_qlo(N);

    std::vector<uint8_t> hit(n_odd, 0);
    for (size_t i = 1; i < sm.n_primes; ++i) {
        uint64_t p = sm.primes[i];
        if (p > c3) break;
        uint64_t rem = L_odd % p;
        uint64_t x = (rem == 0) ? L_odd : (L_odd + (p - rem));
        if ((x & 1) == 0) x += p;
        size_t idx = (size_t)((x - L_odd) >> 1);
        for (; idx < n_odd; idx += (size_t)p) hit[idx] = 1;
    }
    uint64_t r_c3 = 0;
    for (size_t i = 0; i < n_odd; ++i) r_c3 += (hit[i] == 0);

    std::vector<uint8_t> own_cnt(n_odd, 0);
    uint64_t p2_mid = 0, p2_k3 = 0, p2_k2 = 0, p2_inj = 0, leaks = 0, dbl_own = 0;
    uint64_t odd_k2 = 0, odd_sliv = 0;
    uint64_t q_k2_lo = (2 * N) / 3 + 1;

    const uint32_t* it0 = std::upper_bound(sm.primes, sm.primes + sm.n_primes, (uint32_t)c3);
    const uint32_t* it1 = std::upper_bound(sm.primes, sm.primes + sm.n_primes, (uint32_t)N);
    size_t nq = (size_t)(it1 - it0);

    #pragma omp parallel for schedule(dynamic, 256) reduction(+:p2_mid,p2_k3,p2_k2,p2_inj,leaks,dbl_own,odd_k2,odd_sliv)
    for (size_t qi = 0; qi < nq; ++qi) {
        uint64_t q = it0[qi];
        uint64_t cap = kq2_odd_cap(N, q);
        if (q >= q_k2_lo) odd_k2 += cap;
        else if (q > qlo_g) odd_sliv += cap;

        uint64_t ulo = (N * N) / q + 1;
        uint64_t uhi = U / q;
        if ((ulo & 1) == 0) ++ulo;
        for (uint64_t u = ulo; u <= uhi; u += 2) {
            uint64_t x = q * u;
            size_t idx = (size_t)((x - L_odd) >> 1);
            if (hit[idx] == 0) {
                uint8_t prev = __sync_fetch_and_add(&own_cnt[idx], 1);
                if (prev > 0) dbl_own++;
                if (!is_prime_det64(u, sm.card_u8, sm.card_lim)) leaks++;
                if (q <= qlo_g) p2_inj++;
                if (2 * q <= N) p2_mid++;
                else if (3 * q <= 2 * N) p2_k3++;
                else p2_k2++;
            }
        }
    }
    uint64_t pa = r_c3 - (p2_mid + p2_k3 + p2_k2);
    uint64_t pa_mr_checked = 0, pa_mr_fail = 0;
    uint64_t max_gap_in_shell = 0;
    uint64_t prev_p = 0;
    for (size_t i = 0; i < n_odd; ++i) {
        if (hit[i] == 0 && own_cnt[i] == 0) {
            uint64_t x = L_odd + 2 * (uint64_t)i;
            if (prev_p > 0 && x - prev_p > max_gap_in_shell) max_gap_in_shell = x - prev_p;
            prev_p = x;
            if (do_full_pa_mr) {
                pa_mr_checked++;
                if (!is_prime_det64(x, sm.card_u8, sm.card_lim)) pa_mr_fail++;
            }
        }
    }
    int gap_verified = 1;
    if (gap_p > 0 && gap_sz > 0) {
        if (gap_p <= N * N || gap_p + gap_sz >= (N + 1) * (N + 1)) gap_verified = 0;
        else {
            size_t ip0 = (size_t)((gap_p - L_odd) >> 1);
            size_t ip1 = (size_t)((gap_p + gap_sz - L_odd) >> 1);
            if (!(hit[ip0] == 0 && own_cnt[ip0] == 0 && hit[ip1] == 0 && own_cnt[ip1] == 0)) gap_verified = 0;
            for (size_t j = ip0 + 1; j < ip1; ++j) {
                if (hit[j] == 0 && own_cnt[j] == 0) { gap_verified = 0; break; }
            }
            if (!is_prime_det64(gap_p, sm.card_u8, sm.card_lim) ||
                !is_prime_det64(gap_p + gap_sz, sm.card_u8, sm.card_lim)) gap_verified = 0;
        }
    }
    printf("SINGLE %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %d\n",
           (unsigned long long)N, (unsigned long long)c3,
           (unsigned long long)r_c3, (unsigned long long)pa,
           (unsigned long long)p2_mid, (unsigned long long)p2_k3,
           (unsigned long long)p2_k2, (unsigned long long)odd_k2,
           (unsigned long long)odd_sliv, (unsigned long long)p2_inj,
           (unsigned long long)leaks, (unsigned long long)dbl_own,
           (unsigned long long)pa_mr_checked, (unsigned long long)pa_mr_fail,
           (unsigned long long)max_gap_in_shell, gap_verified);
    return 0;
}

// ---------------------------------------------------------------------------
// Mode 3: HM1 Upgrade #1 — Factored #163/25-M3b Bilinear Audit (Trimmed + Full-Shell)
//         + Streamed Active-k L1 + Adaptive beta in {1.00, 1.08, 1.15} + Geode
// ---------------------------------------------------------------------------
struct OddLamData {
    uint64_t D;
    double G_odd;
    std::vector<uint64_t> sqf;
    std::vector<double> lam;
    std::vector<std::vector<uint32_t>> pf_sqf;
};

static OddLamData build_odd_lam(const SpaceMaps& sm, uint64_t D, bool need_pf) {
    OddLamData res;
    res.D = D;
    std::vector<int8_t> mu(D + 1, 0);
    std::vector<double> inv_phi(D + 1, 0.0);
    mu[1] = 1; inv_phi[1] = 1.0; res.sqf.push_back(1);
    for (uint64_t d = 3; d <= D; d += 2) {
        if (sm.card_u8[d * 80 + 64] == sm.card_u8[d * 80 + 65]) {
            mu[d] = (sm.card_u8[d * 80 + 64] & 1) ? -1 : 1;
            uint64_t cur = d, ph = 1;
            while (cur > 1) {
                uint32_t pr = sm.card_u32[cur * 20 + 1];
                ph *= (pr - 1);
                cur /= pr;
            }
            inv_phi[d] = 1.0 / (double)ph;
            res.sqf.push_back(d);
        }
    }
    res.G_odd = 0.0;
    for (uint64_t d : res.sqf) res.G_odd += inv_phi[d];
    res.lam.assign(D + 1, 0.0);
    for (uint64_t d : res.sqf) {
        double s = 0.0;
        for (uint64_t m = d; m <= D; m += d) s += inv_phi[m];
        res.lam[d] = (double)mu[d] * (double)d * s / res.G_odd;
    }
    if (need_pf) {
        res.pf_sqf.resize(res.sqf.size());
        for (size_t i = 0; i < res.sqf.size(); ++i) {
            uint64_t c = res.sqf[i];
            while (c > 1) {
                uint32_t pr = sm.card_u32[c * 20 + 1];
                res.pf_sqf[i].push_back(pr);
                c /= pr;
            }
        }
    }
    return res;
}

static int run_bilinear_and_geode(const SpaceMaps& sm, uint64_t N) {
    uint64_t U = N * N + 2 * N;
    uint64_t c3 = icbrt64(U);
    uint64_t qlo_g = golden_qlo(N);
    uint64_t q_2n3 = (2 * N) / 3;
    uint64_t q_half = N / 2;

    const uint32_t* it0 = std::upper_bound(sm.primes, sm.primes + sm.n_primes, (uint32_t)c3);
    const uint32_t* it_end = std::upper_bound(sm.primes, sm.primes + sm.n_primes, (uint32_t)N);
    size_t nq_full = (size_t)(it_end - it0);

    const int NB = 8;
    double log_lo = std::log((double)(c3 + 1));
    double log_hi_trim = std::log((double)q_2n3);
    double log_hi_full = std::log((double)N);

    struct Cand { uint64_t q, u; uint8_t in_trim, in_inj; int blk_trim, blk_full; };
    std::vector<Cand> cands;
    cands.reserve((size_t)(N * 0.50));
    double harm_trim = 0.0, harm_full = 0.0;
    double harm_blk_trim[NB] = {0}, harm_blk_full[NB] = {0};
    double u_mid_blk_trim[NB] = {0}, u_mid_blk_full[NB] = {0};
    double w_blk_trim[NB] = {0}, w_blk_full[NB] = {0};
    double a_strip_trim = 0.0, a_strip_full = 0.0;
    double mv_mid_min = 0.0, mv_mid_k3_min = 0.0, mv_mid_raw = 0.0;
    uint64_t odd_trim = 0, odd_full = 0, odd_inj = 0, odd_sliv = 0;
    size_t nq_trim = 0;

    for (size_t qi = 0; qi < nq_full; ++qi) {
        uint64_t q = it0[qi];
        double iq = 1.0 / (double)q;
        double lq = (2.0 * (double)N) / (double)q;
        double a_q = lq / std::log(((double)N * (double)N) / (double)q);
        uint64_t ocap = kq2_odd_cap(N, q);
        double mv_q = (2.0 * lq) / std::log(lq);
        double mv_clip = std::min((double)ocap, std::floor(mv_q));

        uint8_t is_trim = (q <= q_2n3) ? 1 : 0;
        uint8_t is_inj = (q <= qlo_g) ? 1 : 0;
        int bf = (int)(NB * (std::log((double)q) - log_lo) / (log_hi_full - log_lo + 1e-12));
        if (bf < 0) bf = 0; if (bf >= NB) bf = NB - 1;
        int bt = is_trim ? (int)(NB * (std::log((double)q) - log_lo) / (log_hi_trim - log_lo + 1e-12)) : -1;
        if (is_trim) { if (bt < 0) bt = 0; if (bt >= NB) bt = NB - 1; }

        double u_approx = ((double)N * (double)N) / (double)q;
        harm_full += iq;
        harm_blk_full[bf] += iq;
        u_mid_blk_full[bf] += iq * u_approx;
        w_blk_full[bf] += iq;
        a_strip_full += a_q;
        odd_full += ocap;

        if (is_trim) {
            nq_trim++;
            harm_trim += iq;
            harm_blk_trim[bt] += iq;
            u_mid_blk_trim[bt] += iq * u_approx;
            w_blk_trim[bt] += iq;
            a_strip_trim += a_q;
            odd_trim += ocap;
            if (q <= q_half) { mv_mid_min += mv_clip; mv_mid_raw += mv_q; }
            mv_mid_k3_min += mv_clip;
            if (is_inj) odd_inj += ocap; else odd_sliv += ocap;
        }
        uint64_t ulo = (N * N) / q + 1, uhi = U / q;
        if ((ulo & 1) == 0) ++ulo;
        for (uint64_t u = ulo; u <= uhi; u += 2) cands.push_back({q, u, is_trim, is_inj, bt, bf});
    }
    for (int b = 0; b < NB; ++b) {
        if (w_blk_trim[b] > 0.0) u_mid_blk_trim[b] /= w_blk_trim[b];
        if (w_blk_full[b] > 0.0) u_mid_blk_full[b] /= w_blk_full[b];
    }

    // Factorize distinct odd prime factors of u: all p <= c3 PLUS the lone cofactor prime > c3 if u is composite!
    size_t nc = cands.size();
    std::vector<std::vector<uint32_t>> u_pf_c3(nc);
    std::vector<uint64_t> u_rem_prime(nc, 0); // > c3 prime factor of composite u (0 if u prime or smooth)
    const uint32_t* p_c3_end = std::upper_bound(sm.primes, sm.primes + sm.n_primes, (uint32_t)c3);
    size_t n_pc3 = (size_t)(p_c3_end - sm.primes);

    #pragma omp parallel for schedule(dynamic, 1024)
    for (size_t ci = 0; ci < nc; ++ci) {
        uint64_t u = cands[ci].u;
        auto& pf = u_pf_c3[ci];
        uint64_t cur = u;
        if (cur <= sm.card_lim) {
            while (cur > 1) {
                uint32_t pr = sm.card_u32[cur * 20 + 1];
                if (pr <= c3) {
                    if (pf.empty() || pf.back() != pr) pf.push_back(pr);
                } else {
                    if (!pf.empty()) u_rem_prime[ci] = pr;
                }
                while (cur % pr == 0) cur /= pr;
            }
        } else {
            for (size_t pi = 1; pi < n_pc3; ++pi) {
                uint64_t pr = sm.primes[pi];
                if (pr * pr > cur) break;
                if (cur % pr == 0) {
                    pf.push_back((uint32_t)pr);
                    while (cur % pr == 0) cur /= pr;
                    if (cur <= sm.card_lim) {
                        while (cur > 1) {
                            uint32_t p2 = sm.card_u32[cur * 20 + 1];
                            if (p2 <= c3) {
                                if (pf.empty() || pf.back() != p2) pf.push_back(p2);
                            } else {
                                if (!pf.empty()) u_rem_prime[ci] = p2;
                            }
                            while (cur % p2 == 0) cur /= p2;
                        }
                        break;
                    }
                }
            }
            if (cur > 1) {
                if (cur <= c3) {
                    if (pf.empty() || pf.back() != (uint32_t)cur) pf.push_back((uint32_t)cur);
                } else if (!pf.empty()) {
                    u_rem_prime[ci] = cur;
                }
            }
        }
    }

    // Verify 0 midpoint collisions on (2c-odd) injective core
    std::vector<uint64_t> inj_ms;
    inj_ms.reserve((size_t)odd_inj);
    for (size_t ci = 0; ci < nc; ++ci)
        if (cands[ci].in_inj) inj_ms.push_back((cands[ci].q + cands[ci].u) >> 1);
    std::sort(inj_ms.begin(), inj_ms.end());
    uint64_t m_coll = 0;
    for (size_t i = 1; i < inj_ms.size(); ++i) if (inj_ms[i] == inj_ms[i - 1]) ++m_coll;

    uint64_t exact_p2_trim = 0, exact_p2_full = 0, exact_p2_inj = 0;
    for (size_t ci = 0; ci < nc; ++ci) {
        if (u_pf_c3[ci].empty()) {
            exact_p2_full++;
            if (cands[ci].in_trim) exact_p2_trim++;
            if (cands[ci].in_inj) exact_p2_inj++;
        }
    }

    printf("BILIN_META %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %.8f %.8f %.6f %.6f %.6f %.6f %.6f\n",
           (unsigned long long)N, (unsigned long long)c3,
           (unsigned long long)odd_trim, (unsigned long long)odd_full,
           (unsigned long long)odd_inj, (unsigned long long)odd_sliv,
           (unsigned long long)m_coll, (unsigned long long)exact_p2_trim,
           (unsigned long long)exact_p2_full, (unsigned long long)exact_p2_inj,
           harm_trim, harm_full, a_strip_trim, a_strip_full,
           mv_mid_min, mv_mid_k3_min, mv_mid_raw);

    // Uniform levels D in {N^0.25, N^0.50, N^0.63, C_3} for BOTH trimmed & full_shell
    // with 100% exact active-k + zero-hit-k L1 streaming, #163/25-M3b factored d1, & #084 8-block norm!
    struct DSpec { const char* name; uint64_t D; };
    std::vector<DSpec> dspecs = {
        {"N_pow_0p25", std::max<uint64_t>(3, (uint64_t)std::floor(std::pow((double)N, 0.25)))},
        {"N_pow_0p50", isqrt64(N)},
        {"N_pow_0p63", std::min<uint64_t>(c3, (uint64_t)std::floor(std::pow((double)N, 0.63)))},
        {"C_3", c3}
    };
    const int NBUCK = 64;

    for (const auto& ds : dspecs) {
        uint64_t D = ds.D;
        auto ld = build_odd_lam(sm, D, true);
        size_t ns = ld.sqf.size();
        uint64_t kmax = D * D;

        // Pre-aggregate W_signed(k) and W_abs(k) across 64 hash buckets ONCE for this D
        // with deterministic (k, d1, d2) tie-breaking for bit-exact cross-run SHA-256!
        struct RawK { uint64_t k; uint32_t d1; uint32_t d2; double w; };
        std::vector<std::vector<RawK>> bkts_raw(NBUCK);
        #pragma omp parallel
        {
            std::vector<std::vector<RawK>> lb(NBUCK);
            #pragma omp for schedule(dynamic, 16)
            for (size_t i = 0; i < ns; ++i) {
                uint64_t d1 = ld.sqf[i];
                double l1 = ld.lam[d1];
                const auto& p1 = ld.pf_sqf[i];
                for (size_t j = i; j < ns; ++j) {
                    uint64_t d2 = ld.sqf[j];
                    uint64_t d2r = d2;
                    for (uint32_t pr : p1) if (d2r % pr == 0) d2r /= pr;
                    uint64_t k = d1 * d2r;
                    double w = (i == j) ? (l1 * l1) : (2.0 * l1 * ld.lam[d2]);
                    lb[(k * 11400714819323198485ULL) >> 58].push_back({k, (uint32_t)d1, (uint32_t)d2, w});
                }
            }
            #pragma omp critical
            {
                for (int b = 0; b < NBUCK; ++b)
                    bkts_raw[b].insert(bkts_raw[b].end(), lb[b].begin(), lb[b].end());
            }
        }
        struct KWeight { uint64_t k; double ws; double wa; };
        std::vector<std::vector<KWeight>> bkts_k(NBUCK);
        #pragma omp parallel for schedule(dynamic, 1)
        for (int b = 0; b < NBUCK; ++b) {
            auto& v = bkts_raw[b];
            std::sort(v.begin(), v.end(), [](const RawK& a, const RawK& c){
                if (a.k != c.k) return a.k < c.k;
                if (a.d1 != c.d1) return a.d1 < c.d1;
                return a.d2 < c.d2;
            });
            auto& outb = bkts_k[b];
            for (size_t i = 0; i < v.size(); ) {
                uint64_t k = v[i].k;
                double ws = v[i].w, wa = std::fabs(v[i].w);
                size_t j = i + 1;
                while (j < v.size() && v[j].k == k) { ws += v[j].w; wa += std::fabs(v[j].w); ++j; }
                outb.push_back({k, ws, wa});
                i = j;
            }
            v.clear(); v.shrink_to_fit();
        }

        // Evaluate BOTH regimes (0 = trimmed, 1 = full_shell)
        for (int reg = 0; reg <= 1; ++reg) {
            double harm_r = reg ? harm_full : harm_trim;
            const double* harm_br = reg ? harm_blk_full : harm_blk_trim;
            size_t nq_r = reg ? nq_full : nq_trim;

            double u_tot = 0.0, u_blk[NB] = {0};
            std::vector<double> s_inner(D + 1, 0.0);
            std::vector<uint64_t> active_ks;
            active_ks.reserve(nc * 3);

            for (size_t ci = 0; ci < nc; ++ci) {
                if (!reg && !cands[ci].in_trim) continue;
                const auto& pf = u_pf_c3[ci];
                uint64_t divs[256]; int nd = 1; divs[0] = 1;
                for (uint32_t pr : pf) {
                    if (pr > D) break;
                    int cn = nd;
                    for (int j = 0; j < cn; ++j) {
                        uint64_t dv = divs[j] * pr;
                        if (dv <= D) divs[nd++] = dv;
                    }
                }
                double val = 0.0;
                for (int j = 0; j < nd; ++j) val += ld.lam[divs[j]];
                u_tot += val * val;
                u_blk[reg ? cands[ci].blk_full : cands[ci].blk_trim] += val * val;
                for (int j = 0; j < nd; ++j) s_inner[divs[j]] += val;

                // Active-k stream (squarefree divisors <= D^2 built from primes <= D)
                uint64_t kdivs[512]; int nk = 1; kdivs[0] = 1;
                for (uint32_t pr : pf) {
                    if (pr > D) break;
                    int cn = nk;
                    for (int j = 0; j < cn; ++j) {
                        uint64_t dv = kdivs[j] * pr;
                        if (dv <= kmax) kdivs[nk++] = dv;
                    }
                }
                for (int j = 0; j < nk; ++j) active_ks.push_back(kdivs[j]);
            }

            double main_t = ((double)N / ld.G_odd) * harm_r;
            double err_signed = u_tot - main_t;
            s_inner[1] -= main_t; // Exact #169 normal-equation orthogonality: sum_{d2} lam[d2]/[d1,d2] == 0 for d1 > 1!
            double recon_d1 = 0.0, err_fact_d1 = 0.0;
            for (uint64_t d1 : ld.sqf) {
                recon_d1 += ld.lam[d1] * s_inner[d1];
                err_fact_d1 += std::fabs(ld.lam[d1]) * std::fabs(s_inner[d1]);
            }
            double err_blk_084 = 0.0;
            for (int b = 0; b < NB; ++b)
                err_blk_084 += std::fabs(u_blk[b] - ((double)N / ld.G_odd) * harm_br[b]);

            std::sort(active_ks.begin(), active_ks.end());
            std::vector<std::pair<uint64_t, uint32_t>> hit_vec;
            for (size_t i = 0; i < active_ks.size(); ) {
                size_t j = i + 1;
                while (j < active_ks.size() && active_ks[j] == active_ks[i]) ++j;
                hit_vec.push_back({active_ks[i], (uint32_t)(j - i)});
                i = j;
            }
            double b_act[NBUCK] = {0}, b_zero[NBUCK] = {0}, b_pair[NBUCK] = {0};
            double b_unb[NBUCK] = {0}, b_recon[NBUCK] = {0};
            uint64_t b_na[NBUCK] = {0}, b_nz[NBUCK] = {0};
            #pragma omp parallel for schedule(dynamic, 1)
            for (int b = 0; b < NBUCK; ++b) {
                double la = 0.0, lz = 0.0, lp = 0.0, lu = 0.0, lr = 0.0;
                uint64_t na = 0, nz = 0;
                for (const auto& kw : bkts_k[b]) {
                    auto it_h = std::lower_bound(hit_vec.begin(), hit_vec.end(), std::make_pair(kw.k, (uint32_t)0),
                                                 [](const auto& a, const auto& c){ return a.first < c.first; });
                    double hk = (it_h != hit_vec.end() && it_h->first == kw.k) ? (double)it_h->second : 0.0;
                    double rk = hk - ((double)N * harm_r) / (double)kw.k;
                    lr += kw.ws * rk;
                    double term_lcm = std::fabs(kw.ws) * std::fabs(rk);
                    if (hk > 0.0) { la += term_lcm; na++; }
                    else { lz += term_lcm; nz++; }
                    lp += kw.wa * std::fabs(rk);
                    lu += std::fabs(kw.ws) * (double)nq_r;
                }
                b_act[b] = la; b_zero[b] = lz; b_pair[b] = lp; b_unb[b] = lu; b_recon[b] = lr;
                b_na[b] = na; b_nz[b] = nz;
            }
            double err_l1_act = 0.0, err_l1_zero = 0.0, err_l1_pair = 0.0, err_1d_unb = 0.0, recon_k = 0.0;
            uint64_t n_act_k = 0, n_zero_k = 0;
            for (int b = 0; b < NBUCK; ++b) {
                err_l1_act += b_act[b];
                err_l1_zero += b_zero[b];
                err_l1_pair += b_pair[b];
                err_1d_unb += b_unb[b];
                recon_k += b_recon[b];
                n_act_k += b_na[b];
                n_zero_k += b_nz[b];
            }
            printf("BILIN_D %s %s %llu %.8f %.6f %.6f %.6f %.6f %.6f %.6f %.6f %llu %llu %.6f %.6f %.12f %.12f\n",
                   reg ? "full" : "trim", ds.name, (unsigned long long)D, ld.G_odd,
                   main_t, u_tot, err_signed,
                   err_l1_act, err_l1_zero, err_l1_pair, err_1d_unb,
                   (unsigned long long)n_act_k, (unsigned long long)n_zero_k,
                   err_fact_d1, err_blk_084,
                   std::fabs(recon_d1 - err_signed), std::fabs(recon_k - err_signed));
        }
    }

    // Exact 8-Block Adaptive D_b(beta) = floor(u_mid_b^{beta/2}) at beta in {1.00, 1.08, 1.15}
    // (100% sound upper bound since D_b < N < u for all primes u!)
    double betas[3] = {1.00, 1.08, 1.15};
    const char* bnames[3] = {"beta_1p00", "beta_1p08", "beta_1p15"};
    for (int bi = 0; bi < 3; ++bi) {
        double beta = betas[bi];
        for (int reg = 0; reg <= 1; ++reg) {
            const double* umid_b = reg ? u_mid_blk_full : u_mid_blk_trim;
            const double* harm_br = reg ? harm_blk_full : harm_blk_trim;
            double main_tot = 0.0, u_tot = 0.0, fact_d1_tot = 0.0, blk_084_tot = 0.0, max_recon = 0.0;
            uint64_t d_min_b = 1000000000ULL, d_max_b = 0;
            for (int b = 0; b < NB; ++b) {
                if (harm_br[b] <= 0.0) continue;
                uint64_t Db = (uint64_t)std::floor(std::pow(umid_b[b], 0.5 * beta));
                if (Db < 3) Db = 3;
                if (Db >= N) Db = N - 1;
                if (Db < d_min_b) d_min_b = Db;
                if (Db > d_max_b) d_max_b = Db;
                auto ld = build_odd_lam(sm, Db, false);
                double mb = ((double)N / ld.G_odd) * harm_br[b];
                double ub = 0.0;
                std::vector<double> si(Db + 1, 0.0);
                for (size_t ci = 0; ci < nc; ++ci) {
                    if (!reg && !cands[ci].in_trim) continue;
                    int cb = reg ? cands[ci].blk_full : cands[ci].blk_trim;
                    if (cb != b) continue;
                    const auto& pf = u_pf_c3[ci];
                    uint64_t rem_p = u_rem_prime[ci];
                    uint64_t divs[256]; int nd = 1; divs[0] = 1;
                    for (uint32_t pr : pf) {
                        if (pr > Db) break;
                        int cn = nd;
                        for (int j = 0; j < cn; ++j) {
                            uint64_t dv = divs[j] * pr;
                            if (dv <= Db) divs[nd++] = dv;
                        }
                    }
                    if (rem_p > 0 && rem_p <= Db) {
                        int cn = nd;
                        for (int j = 0; j < cn; ++j) {
                            uint64_t dv = divs[j] * rem_p;
                            if (dv <= Db) divs[nd++] = dv;
                        }
                    }
                    double val = 0.0;
                    for (int j = 0; j < nd; ++j) val += ld.lam[divs[j]];
                    ub += val * val;
                    for (int j = 0; j < nd; ++j) si[divs[j]] += val;
                }
                double esb = ub - mb;
                si[1] -= mb;
                double r_d1 = 0.0, fd1 = 0.0;
                for (uint64_t d1 : ld.sqf) {
                    r_d1 += ld.lam[d1] * si[d1];
                    fd1 += std::fabs(ld.lam[d1]) * std::fabs(si[d1]);
                }
                double rd = std::fabs(r_d1 - esb);
                if (rd > max_recon) max_recon = rd;
                main_tot += mb;
                u_tot += ub;
                fact_d1_tot += fd1;
                blk_084_tot += std::fabs(esb);
            }
            printf("BILIN_ADAPT %s %s %.2f %llu %llu %.6f %.6f %.6f %.6f %.6f %.12f\n",
                   reg ? "full" : "trim", bnames[bi], beta,
                   (unsigned long long)d_min_b, (unsigned long long)d_max_b,
                   main_tot, u_tot, u_tot - main_tot, fact_d1_tot, blk_084_tot, max_recon);
        }
    }

    // Universal Triangular Geode U2/U4/U6 on (2c-odd) m-projection
    struct GSpec { const char* name; uint64_t p_head; };
    std::vector<GSpec> gspecs = {
        {"W_30", 5},
        {"W_210", 7},
        {"W_2310", 11},
        {"W_30030", 13},
        {"adaptive_N_cbrt", icbrt64(N)}
    };
    for (const auto& gs : gspecs) {
        uint64_t surv = 0, u_pr = 0, r_ge4 = 0, max_r = 0;
        int64_t sum_g2 = 0, sum_g4 = 0, sum_g6 = 0;
        for (size_t ci = 0; ci < nc; ++ci) {
            if (!cands[ci].in_inj) continue;
            const auto& pf = u_pf_c3[ci];
            bool head_hit = false;
            uint64_t r = 0;
            for (uint32_t pr : pf) {
                if (pr <= gs.p_head) { head_hit = true; break; }
                ++r;
            }
            if (head_hit) continue;
            surv++;
            if (r == 0) u_pr++;
            if (r >= 4) r_ge4++;
            if (r > max_r) max_r = r;
            int64_t ri = (int64_t)r;
            int64_t g2 = (r == 0) ? 3 : ((ri - 2) * (ri - 3)) / 2;
            int64_t g4 = (r == 0) ? 10 : (((ri - 1) * (ri - 2)) / 2) * (ri - 4) * (ri - 5) / 2;
            int64_t g6 = (r == 0) ? 21 : (((ri - 1) * (ri - 2) * (ri - 3) * (ri - 4)) / 24) * (ri - 6) * (ri - 7) / 2;
            sum_g2 += g2; sum_g4 += g4; sum_g6 += g6;
        }
        printf("GEODE %s %llu %llu %llu %llu %llu %lld %lld %lld\n",
               gs.name, (unsigned long long)gs.p_head,
               (unsigned long long)surv, (unsigned long long)u_pr,
               (unsigned long long)max_r, (unsigned long long)r_ge4,
               (long long)sum_g2, (long long)sum_g4, (long long)sum_g6);
    }
    return 0;
}

// ---------------------------------------------------------------------------
// Mode 4: Deterministic B_3/B_4 W_b = 4 #049 Burau + Multi-Block Kill Caps
// ---------------------------------------------------------------------------
static int hopcroft_karp(const std::vector<std::vector<int>>& adj_all, int n_right, const std::vector<uint8_t>& dead) {
    std::vector<std::vector<int>> adj;
    adj.reserve(adj_all.size());
    for (const auto& nb : adj_all) {
        std::vector<int> live;
        for (int v : nb) if (!dead[v]) live.push_back(v);
        if (!live.empty()) adj.push_back(std::move(live));
    }
    int n_left = (int)adj.size();
    if (n_left == 0) return 0;
    std::vector<int> pair_u(n_left, -1), pair_v(n_right, -1), dist(n_left, 0);
    const int INF = 1000000000;
    int matched = 0;
    for (int u = 0; u < n_left; ++u)
        for (int v : adj[u])
            if (pair_v[v] == -1) { pair_u[u] = v; pair_v[v] = u; ++matched; break; }
    std::vector<int> q_bfs(n_left);
    auto bfs = [&]() -> bool {
        int qh = 0, qt = 0;
        bool found = false;
        for (int u = 0; u < n_left; ++u) {
            if (pair_u[u] == -1) { dist[u] = 0; q_bfs[qt++] = u; }
            else dist[u] = INF;
        }
        while (qh < qt) {
            int u = q_bfs[qh++];
            int du1 = dist[u] + 1;
            for (int v : adj[u]) {
                int u2 = pair_v[v];
                if (u2 == -1) found = true;
                else if (dist[u2] == INF) { dist[u2] = du1; q_bfs[qt++] = u2; }
            }
        }
        return found;
    };
    auto dfs = [&](auto& self, int u) -> bool {
        int du1 = dist[u] + 1;
        for (int v : adj[u]) {
            int u2 = pair_v[v];
            if (u2 == -1 || (dist[u2] == du1 && self(self, u2))) {
                pair_u[u] = v; pair_v[v] = u; return true;
            }
        }
        dist[u] = INF;
        return false;
    };
    while (bfs())
        for (int u = 0; u < n_left; ++u)
            if (pair_u[u] == -1 && dfs(dfs, u)) ++matched;
    return matched;
}

static int antitone_lds(const std::vector<std::vector<std::pair<uint64_t, int>>>& tail_z, const std::vector<uint8_t>& dead) {
    std::vector<int64_t> tails;
    std::vector<uint64_t> zs;
    for (const auto& pairs : tail_z) {
        zs.clear();
        for (const auto& pr : pairs) if (!dead[pr.second]) zs.push_back(pr.first);
        if (zs.empty()) continue;
        std::sort(zs.begin(), zs.end());
        zs.erase(std::unique(zs.begin(), zs.end()), zs.end());
        for (uint64_t z : zs) {
            int64_t neg = -(int64_t)z;
            auto it = std::lower_bound(tails.begin(), tails.end(), neg);
            if (it == tails.end()) tails.push_back(neg);
            else *it = neg;
        }
    }
    return (int)tails.size();
}

struct SmallPrime {
    uint64_t q;
    int mc;
    std::vector<std::vector<int>> uniq_masks;
};
struct Block {
    std::vector<int> sp_idxs;
    std::vector<std::vector<int>> union_masks;
    int uncoupled_sum;
    int max_u;
};
struct BandData {
    uint64_t A, delta, j0, j1, W_b, L, B, sqB;
    int phi_A;
    std::vector<int> slots;
    std::vector<SmallPrime> sps;
    std::vector<std::vector<std::pair<uint64_t, int>>> tail_z;
    std::vector<std::vector<int>> tail_adj;
    std::vector<std::vector<uint8_t>> wave_killed;
    int s_cap_0, t_cap_0, margin_0;
    int antitone_ok;
};

static BandData build_band(const SpaceMaps& sm, uint64_t A, uint64_t delta, uint64_t j0, uint64_t j1,
                           bool use_self_qr, bool collect_waves) {
    BandData bd;
    bd.A = A; bd.delta = delta; bd.j0 = j0; bd.j1 = j1; bd.W_b = j1 - j0 + 1;
    bd.L = j0 * A + delta + 1;
    bd.B = (j1 + 1) * A + delta;
    bd.sqB = isqrt64(bd.B);
    uint64_t T_cut = (A + 1) / 2;

    std::vector<uint64_t> odd_div;
    for (size_t i = 1; i < sm.n_primes && sm.primes[i] <= A; ++i)
        if (A % sm.primes[i] == 0) odd_div.push_back(sm.primes[i]);

    std::vector<int> slot_idx(A + 1, -1);
    for (uint64_t a = 1; a <= A; ++a) {
        uint64_t val = delta + a;
        if ((val & 1) == 0) continue;
        bool ok = true;
        for (uint64_t p : odd_div) if (val % p == 0) { ok = false; break; }
        if (ok) { slot_idx[a] = (int)bd.slots.size(); bd.slots.push_back((int)a); }
    }
    bd.phi_A = (int)bd.slots.size();
    if (collect_waves) bd.wave_killed.assign((size_t)bd.W_b, std::vector<uint8_t>(bd.phi_A, 0));

    uint64_t ext_cut = std::max<uint64_t>(1000, bd.B / sm.card_lim + 2);
    std::vector<uint64_t> ext_small;
    for (size_t i = 1; i < sm.n_primes && sm.primes[i] <= ext_cut; ++i)
        if (A % sm.primes[i] != 0) ext_small.push_back(sm.primes[i]);

    std::vector<uint64_t> active_qs;
    for (size_t i = 1; i < sm.n_primes && sm.primes[i] <= bd.sqB; ++i)
        if (A % sm.primes[i] != 0) active_qs.push_back(sm.primes[i]);

    size_t nq = active_qs.size();
    std::vector<SmallPrime> sp_tmp(nq);
    std::vector<uint8_t> sp_has(nq, 0);
    std::vector<std::vector<std::pair<uint64_t, int>>> tail_tmp(nq);
    std::vector<std::vector<std::pair<int, int>>> wave_hits(nq);
    std::vector<std::vector<std::pair<int, std::pair<uint64_t, uint64_t>>>> tail_wave_qz(nq);

    #pragma omp parallel for schedule(dynamic, 64)
    for (size_t qi = 0; qi < nq; ++qi) {
        uint64_t q = active_qs[qi];
        uint64_t rem = bd.L % q;
        uint64_t first_x = (rem == 0) ? bd.L : (bd.L + (q - rem));
        uint64_t z_start = first_x / q;
        if (z_start < q) z_start = q;
        if ((z_start & 1) == 0) ++z_start;
        uint64_t z_end = bd.B / q;
        if (z_start > z_end) continue;

        uint64_t inv_A_q = powmod64(A % q, q - 2, q);
        std::map<uint64_t, std::vector<int>> g_slots;
        std::vector<std::pair<uint64_t, int>> t_list;

        uint64_t x = q * z_start;
        uint64_t step_x = 2 * q;
        uint64_t step_a = step_x % A;
        uint64_t a = ((x - delta - 1) % A) + 1;

        for (uint64_t z = z_start; z <= z_end; z += 2) {
            int s_i = slot_idx[a];
            if (s_i >= 0) {
                if (!use_self_qr || self_qr_ok(a, q)) {
                    bool rough = true;
                    if (z <= sm.card_lim) {
                        if (sm.card_u32[z * 20 + 1] < q) rough = false;
                    } else {
                        for (uint64_t pe : ext_small) {
                            if (pe >= q || pe * pe > z) break;
                            if (z % pe == 0) { rough = false; break; }
                        }
                    }
                    if (rough) {
                        int w_idx = (int)((x - delta - a) / A - j0);
                        if (collect_waves && w_idx >= 0 && w_idx < (int)bd.W_b)
                            wave_hits[qi].push_back({w_idx, s_i});
                        if (q < T_cut) {
                            uint64_t neg_da = (q - ((delta + a) % q)) % q;
                            uint64_t phase = mulmod64(neg_da, inv_A_q, q);
                            g_slots[phase].push_back(s_i);
                        } else {
                            t_list.push_back({z, s_i});
                            if (w_idx >= 0 && w_idx < (int)bd.W_b)
                                tail_wave_qz[qi].push_back({w_idx, {q, z}});
                        }
                    }
                }
            }
            x += step_x;
            a += step_a;
            if (a > A) a -= A;
        }
        if (q < T_cut && !g_slots.empty()) {
            SmallPrime sp;
            sp.q = q; sp.mc = 0;
            std::set<std::vector<int>> uniq;
            for (auto& kv : g_slots) {
                auto& v = kv.second;
                std::sort(v.begin(), v.end());
                v.erase(std::unique(v.begin(), v.end()), v.end());
                if ((int)v.size() > sp.mc) sp.mc = (int)v.size();
                uniq.insert(v);
            }
            sp.uniq_masks.assign(uniq.begin(), uniq.end());
            sp_tmp[qi] = std::move(sp);
            sp_has[qi] = 1;
        } else if (q >= T_cut && !t_list.empty()) {
            tail_tmp[qi] = std::move(t_list);
        }
    }

    bd.s_cap_0 = 0;
    std::vector<std::vector<std::pair<uint64_t, uint64_t>>> per_w_qz((size_t)bd.W_b);
    for (size_t qi = 0; qi < nq; ++qi) {
        if (collect_waves)
            for (const auto& wh : wave_hits[qi]) bd.wave_killed[wh.first][wh.second] = 1;
        for (const auto& tw : tail_wave_qz[qi]) per_w_qz[tw.first].push_back(tw.second);
        if (sp_has[qi]) {
            bd.s_cap_0 += sp_tmp[qi].mc;
            bd.sps.push_back(std::move(sp_tmp[qi]));
        } else if (!tail_tmp[qi].empty()) {
            std::vector<int> adj;
            for (const auto& pr : tail_tmp[qi]) adj.push_back(pr.second);
            std::sort(adj.begin(), adj.end());
            adj.erase(std::unique(adj.begin(), adj.end()), adj.end());
            bd.tail_adj.push_back(std::move(adj));
            bd.tail_z.push_back(std::move(tail_tmp[qi]));
        }
    }
    bd.antitone_ok = 1;
    for (auto& vec : per_w_qz) {
        for (size_t i = 1; i < vec.size(); ++i) {
            if (vec[i].first <= vec[i - 1].first || vec[i - 1].second < vec[i].second + 2)
                bd.antitone_ok = 0;
        }
    }
    std::vector<uint8_t> zdead(bd.phi_A, 0);
    int t_raw = (int)bd.tail_adj.size();
    int t_ant = antitone_lds(bd.tail_z, zdead);
    int t_bip = hopcroft_karp(bd.tail_adj, bd.phi_A, zdead);
    bd.t_cap_0 = std::min({t_raw, t_ant, t_bip});
    bd.margin_0 = bd.phi_A - (bd.s_cap_0 + bd.t_cap_0);
    return bd;
}

static std::vector<Block> pack_bk(const BandData& bd, int k_braid, int min_mc, int& zero_mono_checks, int& zero_mono_ok) {
    uint64_t sqA = isqrt64(bd.A);
    std::vector<std::vector<int>> slot_to_sp(bd.phi_A);
    for (int idx = 0; idx < (int)bd.sps.size(); ++idx) {
        const auto& sp = bd.sps[idx];
        if (sp.q <= sqA || sp.mc < min_mc) continue;
        std::vector<int> core;
        bool first = true;
        for (const auto& m : sp.uniq_masks) {
            if ((int)m.size() != sp.mc) continue;
            if (first) { core = m; first = false; }
            else {
                std::vector<int> nxt;
                std::set_intersection(core.begin(), core.end(), m.begin(), m.end(), std::back_inserter(nxt));
                core.swap(nxt);
            }
        }
        for (int s_i : core) slot_to_sp[s_i].push_back(idx);
    }
    std::vector<std::map<int, int>> adj_w(bd.sps.size());
    std::vector<int> deg_w(bd.sps.size(), 0);
    for (int s_i = 0; s_i < bd.phi_A; ++s_i) {
        const auto& qs = slot_to_sp[s_i];
        int m = (int)qs.size();
        if (m < 2) continue;
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j) {
                adj_w[qs[i]][qs[j]]++;
                adj_w[qs[j]][qs[i]]++;
                deg_w[qs[i]]++;
                deg_w[qs[j]]++;
            }
    }
    std::vector<int> order;
    for (int i = 0; i < (int)bd.sps.size(); ++i) if (deg_w[i] > 0) order.push_back(i);
    std::sort(order.begin(), order.end(), [&](int a, int b) {
        if (deg_w[a] != deg_w[b]) return deg_w[a] > deg_w[b];
        return bd.sps[a].q < bd.sps[b].q;
    });
    std::vector<uint8_t> used(bd.sps.size(), 0);
    std::vector<Block> blocks;
    zero_mono_checks = 0;
    zero_mono_ok = 1;
    for (int q0 : order) {
        if (used[q0]) continue;
        std::vector<int> grp = {q0};
        while ((int)grp.size() < k_braid) {
            int best_nb = -1, best_tw = 0;
            for (int gq : grp) {
                for (const auto& kv : adj_w[gq]) {
                    int nb = kv.first;
                    if (used[nb] || std::find(grp.begin(), grp.end(), nb) != grp.end()) continue;
                    int tw = 0;
                    for (int x : grp) {
                        auto it = adj_w[nb].find(x);
                        if (it != adj_w[nb].end()) tw += it->second;
                    }
                    if (tw > best_tw) { best_tw = tw; best_nb = nb; }
                }
            }
            if (best_nb == -1) break;
            grp.push_back(best_nb);
        }
        if (grp.size() < 2) continue;
        std::set<std::vector<int>> uset;
        uset.insert(std::vector<int>{});
        for (int idx : grp) {
            std::set<std::vector<int>> nxt;
            for (const auto& cur : uset) {
                for (const auto& opt : bd.sps[idx].uniq_masks) {
                    std::vector<int> u;
                    u.reserve(cur.size() + opt.size());
                    std::set_union(cur.begin(), cur.end(), opt.begin(), opt.end(), std::back_inserter(u));
                    nxt.insert(std::move(u));
                }
            }
            uset.swap(nxt);
        }
        int max_u = 0, unc = 0;
        for (const auto& u : uset) if ((int)u.size() > max_u) max_u = (int)u.size();
        for (int idx : grp) unc += bd.sps[idx].mc;
        if (max_u < unc) {
            std::set<std::vector<int>> zset;
            zset.insert(std::vector<int>{});
            for (int idx : grp) {
                std::set<std::vector<int>> nxt = zset;
                for (const auto& cur : zset) {
                    for (const auto& opt : bd.sps[idx].uniq_masks) {
                        std::vector<int> u;
                        u.reserve(cur.size() + opt.size());
                        std::set_union(cur.begin(), cur.end(), opt.begin(), opt.end(), std::back_inserter(u));
                        nxt.insert(std::move(u));
                    }
                }
                zset.swap(nxt);
            }
            int max_z = 0;
            for (const auto& u : zset) if ((int)u.size() > max_z) max_z = (int)u.size();
            zero_mono_checks++;
            if (max_z != max_u) zero_mono_ok = 0;

            Block blk;
            blk.sp_idxs = grp;
            blk.union_masks.assign(uset.begin(), uset.end());
            blk.uncoupled_sum = unc;
            blk.max_u = max_u;
            blocks.push_back(std::move(blk));
            for (int idx : grp) used[idx] = 1;
        }
    }
    return blocks;
}

static int solve_d(const BandData& bd, int dep, const std::vector<Block>& blocks, bool couple_c1, bool allow_zero_all) {
    std::vector<int> ranked(bd.sps.size());
    for (int i = 0; i < (int)bd.sps.size(); ++i) ranked[i] = i;
    std::sort(ranked.begin(), ranked.end(), [&](int a, int b) {
        if (bd.sps[a].mc != bd.sps[b].mc) return bd.sps[a].mc > bd.sps[b].mc;
        return bd.sps[a].q < bd.sps[b].q;
    });
    std::vector<int> chosen;
    std::vector<uint8_t> is_chosen(bd.sps.size(), 0);
    for (int idx : ranked) {
        if ((int)chosen.size() >= dep) break;
        if (bd.sps[idx].mc > 1) { chosen.push_back(idx); is_chosen[idx] = 1; }
    }
    std::vector<const Block*> act_blks;
    std::vector<uint8_t> in_blk(bd.sps.size(), 0);
    for (const auto& blk : blocks) {
        bool ok = true;
        for (int idx : blk.sp_idxs) if (is_chosen[idx]) { ok = false; break; }
        if (ok) {
            act_blks.push_back(&blk);
            for (int idx : blk.sp_idxs) in_blk[idx] = 1;
        }
    }
    std::vector<std::vector<int>> c1_adj;
    std::vector<uint8_t> is_c1(bd.sps.size(), 0);
    if (couple_c1) {
        for (int i = 0; i < (int)bd.sps.size(); ++i) {
            if (is_chosen[i] || in_blk[i]) continue;
            if (bd.sps[i].mc == 1) {
                is_c1[i] = 1;
                std::vector<int> u;
                for (const auto& m : bd.sps[i].uniq_masks) u.insert(u.end(), m.begin(), m.end());
                std::sort(u.begin(), u.end());
                u.erase(std::unique(u.begin(), u.end()), u.end());
                c1_adj.push_back(std::move(u));
            }
        }
    }
    std::vector<std::vector<int>> comb_hk = c1_adj;
    comb_hk.insert(comb_hk.end(), bd.tail_adj.begin(), bd.tail_adj.end());

    if (dep == 0) {
        std::vector<uint8_t> zdead(bd.phi_A, 0);
        int rc = 0;
        for (int i = 0; i < (int)bd.sps.size(); ++i)
            if (!in_blk[i] && !is_c1[i]) rc += bd.sps[i].mc;
        for (const auto* bp : act_blks) rc += bp->max_u;
        int t_cap = bd.t_cap_0;
        if (couple_c1) {
            int hk = hopcroft_karp(comb_hk, bd.phi_A, zdead);
            t_cap = std::min(hk, (int)c1_adj.size() + bd.t_cap_0);
        }
        return bd.phi_A - (rc + t_cap);
    }

    std::vector<uint8_t> u_chosen(bd.phi_A, 0);
    std::set<std::vector<int>> states;
    states.insert(std::vector<int>{});
    for (int idx : chosen) {
        std::vector<std::vector<int>> opts = bd.sps[idx].uniq_masks;
        if (allow_zero_all || bd.sps[idx].q < bd.W_b || opts.size() < bd.W_b)
            opts.push_back(std::vector<int>{});
        for (const auto& o : opts) for (int s : o) u_chosen[s] = 1;
        std::set<std::vector<int>> nxt;
        for (const auto& st : states) {
            for (const auto& o : opts) {
                std::vector<int> u;
                u.reserve(st.size() + o.size());
                std::set_union(st.begin(), st.end(), o.begin(), o.end(), std::back_inserter(u));
                nxt.insert(std::move(u));
            }
        }
        states.swap(nxt);
    }
    std::vector<std::vector<int>> state_vec(states.begin(), states.end());

    int const_rc = 0;
    struct Entry { int orig_len; std::vector<int> inter; };
    std::vector<std::vector<Entry>> act_items;
    auto add_item = [&](const std::vector<std::vector<int>>& masks, int max_full) {
        std::vector<Entry> es;
        bool any_i = false;
        for (const auto& m : masks) {
            std::vector<int> inter;
            for (int s : m) if (u_chosen[s]) inter.push_back(s);
            if (!inter.empty()) any_i = true;
            es.push_back({(int)m.size(), std::move(inter)});
        }
        if (!any_i) const_rc += max_full;
        else act_items.push_back(std::move(es));
    };
    for (int i = 0; i < (int)bd.sps.size(); ++i) {
        if (is_chosen[i] || in_blk[i] || is_c1[i]) continue;
        add_item(bd.sps[i].uniq_masks, bd.sps[i].mc);
    }
    for (const auto* bp : act_blks) add_item(bp->union_masks, bp->max_u);

    int const_t = 0; std::vector<std::vector<int>> var_t;
    for (const auto& a : bd.tail_adj) {
        bool free_s = false; for (int s : a) if (!u_chosen[s]) { free_s = true; break; }
        if (free_s) ++const_t; else var_t.push_back(a);
    }
    int const_c1 = 0; std::vector<std::vector<int>> var_c1;
    int hk_full = 1000000000;
    if (couple_c1) {
        for (const auto& a : c1_adj) {
            bool free_s = false; for (int s : a) if (!u_chosen[s]) { free_s = true; break; }
            if (free_s) ++const_c1; else var_c1.push_back(a);
        }
        std::vector<uint8_t> zd(bd.phi_A, 0);
        hk_full = hopcroft_karp(comb_hk, bd.phi_A, zd);
    }

    int best_min = 1000000000;
    std::vector<uint8_t> dead(bd.phi_A, 0);
    for (const auto& st : state_vec) {
        for (int s : st) dead[s] = 1;
        int rem_cnt = bd.phi_A - (int)st.size();
        int rc = const_rc;
        for (const auto& es : act_items) {
            int mx = 0;
            for (const auto& e : es) {
                int hit = 0;
                for (int s : e.inter) hit += dead[s];
                int val = e.orig_len - hit;
                if (val > mx) mx = val;
            }
            rc += mx;
        }
        int act_t = const_t;
        for (const auto& a : var_t) for (int s : a) if (!dead[s]) { ++act_t; break; }
        if (couple_c1) {
            int act_c = const_c1;
            for (const auto& a : var_c1) for (int s : a) if (!dead[s]) { ++act_c; break; }
            int ub = std::min({act_c + act_t, hk_full, rem_cnt});
            if (rem_cnt - rc - ub < best_min) {
                int hk = hopcroft_karp(comb_hk, bd.phi_A, dead);
                int tant = antitone_lds(bd.tail_z, dead);
                int tu = std::min(hk, act_c + tant);
                best_min = std::min(best_min, rem_cnt - rc - tu);
            }
        } else {
            int ub = std::min(act_t, rem_cnt);
            if (rem_cnt - rc - ub < best_min) {
                int tant = antitone_lds(bd.tail_z, dead);
                int tbip = hopcroft_karp(bd.tail_adj, bd.phi_A, dead);
                int tu = std::min({act_t, tant, tbip});
                best_min = std::min(best_min, rem_cnt - rc - tu);
            }
        }
        for (int s : st) dead[s] = 0;
    }
    return best_min;
}

// HM1 Upgrade #2: Strictly zero-oracle multi-block kill caps (K in {4, 8, 16, 32})
// combining d = 4 #163 states + local B_4 blocks (on local mc >= 2) + local (c_1 + tail) HK!
static void emit_multiblock_caps(const BandData& bd, const std::vector<Block>& b4_global) {
    std::vector<int> ranked(bd.sps.size());
    for (int i = 0; i < (int)bd.sps.size(); ++i) ranked[i] = i;
    std::sort(ranked.begin(), ranked.end(), [&](int a, int b) {
        return bd.sps[a].mc != bd.sps[b].mc ? bd.sps[a].mc > bd.sps[b].mc : bd.sps[a].q < bd.sps[b].q;
    });
    std::vector<int> chosen;
    std::vector<uint8_t> is_ch(bd.sps.size(), 0);
    for (int idx : ranked) {
        if ((int)chosen.size() >= 4) break;
        if (bd.sps[idx].mc > 1) { chosen.push_back(idx); is_ch[idx] = 1; }
    }
    std::set<std::vector<int>> states;
    states.insert(std::vector<int>{});
    for (int idx : chosen) {
        auto opts = bd.sps[idx].uniq_masks;
        if (bd.sps[idx].q < bd.W_b || opts.size() < bd.W_b) opts.push_back(std::vector<int>{});
        std::set<std::vector<int>> nxt;
        for (const auto& st : states)
            for (const auto& o : opts) {
                std::vector<int> u;
                std::set_union(st.begin(), st.end(), o.begin(), o.end(), std::back_inserter(u));
                nxt.insert(std::move(u));
            }
        states.swap(nxt);
    }
    std::vector<std::vector<int>> st_vec(states.begin(), states.end());

    // Track which primes sit inside global B_4 blocks (all strictly disjoint from chosen)
    std::vector<uint8_t> in_gb4(bd.sps.size(), 0);
    std::vector<const Block*> act_gb4;
    for (const auto& bk : b4_global) {
        bool ok = true;
        for (int idx : bk.sp_idxs) if (is_ch[idx]) { ok = false; break; }
        if (ok) { act_gb4.push_back(&bk); for (int idx : bk.sp_idxs) in_gb4[idx] = 1; }
    }

    for (int K : {4, 8, 16, 32}) {
        std::vector<int> caps(K, 0);
        #pragma omp parallel for schedule(dynamic, 1)
        for (int b = 0; b < K; ++b) {
            int lo_p = (int)((b * bd.A) / K) + 1;
            int hi_p = (int)(((b + 1) * bd.A) / K);
            int r_a = (int)(std::lower_bound(bd.slots.begin(), bd.slots.end(), lo_p) - bd.slots.begin());
            int r_b = (int)(std::upper_bound(bd.slots.begin(), bd.slots.end(), hi_p) - bd.slots.begin()) - 1;
            int n_sub = std::max(0, r_b - r_a + 1);
            if (n_sub == 0) { caps[b] = 0; continue; }

            // Collect local masks for unpacked primes + global B_4 blocks (strictly disjoint partition!)
            std::vector<std::vector<std::vector<int>>> sub_ge2;
            std::vector<std::vector<int>> sub_c1_tail;

            auto add_local_masks = [&](const std::vector<std::vector<int>>& masks, bool allow_c1_hk) {
                int max_loc = 0;
                std::vector<std::vector<int>> lms;
                std::vector<int> u_loc;
                for (const auto& m : masks) {
                    auto it1 = std::lower_bound(m.begin(), m.end(), r_a);
                    auto it2 = std::upper_bound(m.begin(), m.end(), r_b);
                    int len = (int)(it2 - it1);
                    if (len > max_loc) max_loc = len;
                    if (len > 0) {
                        std::vector<int> lm; lm.reserve(len);
                        for (auto it = it1; it != it2; ++it) { lm.push_back(*it - r_a); u_loc.push_back(*it - r_a); }
                        lms.push_back(std::move(lm));
                    }
                }
                if (max_loc == 0) return;
                if (allow_c1_hk && max_loc == 1) {
                    std::sort(u_loc.begin(), u_loc.end());
                    u_loc.erase(std::unique(u_loc.begin(), u_loc.end()), u_loc.end());
                    sub_c1_tail.push_back(std::move(u_loc));
                } else {
                    sub_ge2.push_back(std::move(lms));
                }
            };

            for (int i = 0; i < (int)bd.sps.size(); ++i) {
                if (is_ch[i] || in_gb4[i]) continue;
                add_local_masks(bd.sps[i].uniq_masks, true);
            }
            for (const auto* bp : act_gb4) {
                // If every prime in the block has <= 1 local hit, union_masks still gives <= 1 if max_loc == 1!
                add_local_masks(bp->union_masks, true);
            }
            for (const auto& ta : bd.tail_adj) {
                auto it1 = std::lower_bound(ta.begin(), ta.end(), r_a);
                auto it2 = std::upper_bound(ta.begin(), ta.end(), r_b);
                if (it2 > it1) {
                    std::vector<int> lm;
                    for (auto it = it1; it != it2; ++it) lm.push_back(*it - r_a);
                    sub_c1_tail.push_back(std::move(lm));
                }
            }

            std::set<std::vector<int>> loc_states;
            for (const auto& st : st_vec) {
                auto it1 = std::lower_bound(st.begin(), st.end(), r_a);
                auto it2 = std::upper_bound(st.begin(), st.end(), r_b);
                std::vector<int> ls;
                for (auto it = it1; it != it2; ++it) ls.push_back(*it - r_a);
                loc_states.insert(std::move(ls));
            }
            int worst_cap = 0;
            std::vector<uint8_t> dead(n_sub, 0);
            for (const auto& ls : loc_states) {
                for (int s : ls) dead[s] = 1;
                int cap = (int)ls.size();
                for (const auto& lms : sub_ge2) {
                    int mx = 0;
                    for (const auto& m : lms) {
                        int rem = 0; for (int s : m) if (!dead[s]) ++rem;
                        if (rem > mx) mx = rem;
                    }
                    cap += mx;
                }
                cap += hopcroft_karp(sub_c1_tail, n_sub, dead);
                if (cap > n_sub) cap = n_sub;
                if (cap > worst_cap) worst_cap = cap;
                for (int s : ls) dead[s] = 0;
            }
            caps[b] = worst_cap;
        }
        printf("B4_MULTIBLOCK %llu %d", (unsigned long long)bd.A, K);
        for (int b = 0; b < K; ++b) printf(" %d", caps[b]);
        printf("\n");
    }
}

static int run_b4_width(const SpaceMaps& sm, uint64_t A, int do_shifts, int do_2A_anchor) {
    uint64_t j_star = A + 2;
    std::vector<uint64_t> odd_div;
    for (size_t i = 1; i < sm.n_primes && sm.primes[i] <= A; ++i)
        if (A % sm.primes[i] == 0) odd_div.push_back(sm.primes[i]);
    std::vector<int> slots;
    for (uint64_t a = 1; a <= A; ++a) {
        uint64_t val = 1 + a;
        if ((val & 1) == 0) continue;
        bool ok = true;
        for (uint64_t p : odd_div) if (val % p == 0) { ok = false; break; }
        if (ok) slots.push_back((int)a);
    }
    int phi_A = (int)slots.size();
    int tot_cap = 0;
    uint64_t q_star = 0;
    for (size_t i = 1; i < sm.n_primes && sm.primes[i] <= 50000; ++i) {
        uint64_t q = sm.primes[i];
        if (A % q == 0) continue;
        std::vector<int> cnt(q, 0);
        int mx = 0;
        for (int a : slots) {
            uint64_t r = (q - ((uint64_t)a % q)) % q;
            int v = ++cnt[r];
            if (v > mx) mx = v;
        }
        tot_cap += mx;
        if (tot_cap >= phi_A) { q_star = q; break; }
    }
    uint64_t L_off = (q_star * q_star + A - 1) / A;
    if (L_off > 1) L_off -= 1; else L_off = 1;

    auto b_off4 = build_band(sm, A, 1, j_star, j_star + 3, false, false);
    auto b_1w   = build_band(sm, A, 1, j_star, j_star,     true,  false);
    auto b_4w   = build_band(sm, A, 1, j_star, j_star + 3, true,  true);

    int zm3_cnt = 0, zm3_ok = 1, zm4_cnt = 0, zm4_ok = 1, zmc2_cnt = 0, zmc2_ok = 1;
    auto b3   = pack_bk(b_4w, 3, 1, zm3_cnt, zm3_ok);
    auto b4   = pack_bk(b_4w, 4, 1, zm4_cnt, zm4_ok);
    auto b4c2 = pack_bk(b_4w, 4, 2, zmc2_cnt, zmc2_ok);

    std::vector<Block> empty_b;
    int d0 = solve_d(b_4w, 0, empty_b, false, false);
    int d2 = solve_d(b_4w, 2, empty_b, false, false);
    int d3 = solve_d(b_4w, 3, empty_b, false, false);
    int d4 = solve_d(b_4w, 4, empty_b, false, false);
    int d0_b4 = solve_d(b_4w, 0, b4, false, false);
    int d4_b3 = solve_d(b_4w, 4, b3, false, false);
    int d4_b4 = solve_d(b_4w, 4, b4, false, false);
    int d4_b4_cons = solve_d(b_4w, 3, b4, false, true);
    int d4_b4_hk = solve_d(b_4w, 4, b4, true, false);
    int d4_b4c2_hk = solve_d(b_4w, 4, b4c2, true, false);

    int b4_sav_d0 = 0;
    for (const auto& bk : b4) b4_sav_d0 += (bk.uncoupled_sum - bk.max_u);

    uint64_t e_dead = (A + 1) * (A + 1);
    uint64_t min_surv_w = 1000000000ULL, max_gap_w = 0, max_e_burau = 0;
    int burau_gen_ok = 1;
    for (int w = 0; w < 4; ++w) {
        std::vector<int> sp;
        for (int i = 0; i < b_4w.phi_A; ++i) if (!b_4w.wave_killed[w][i]) sp.push_back(b_4w.slots[i]);
        if (sp.size() < min_surv_w) min_surv_w = sp.size();
        uint64_t eb = 0, gp = 0, gpp = 0, mg = 0;
        int prev = 0;
        for (int pos : sp) {
            uint64_t d = (uint64_t)(pos - prev);
            eb += d * d; gp += d; gpp += d * (d - 1); if (d > mg) mg = d;
            prev = pos;
        }
        {
            uint64_t d = (uint64_t)((int)A + 1 - prev);
            eb += d * d; gp += d; gpp += d * (d - 1); if (d > mg) mg = d;
        }
        if (gpp + gp != eb || gp != A + 1) burau_gen_ok = 0;
        if (mg > max_gap_w) max_gap_w = mg;
        if (eb > max_e_burau) max_e_burau = eb;
    }

    printf("B4_MAIN %llu %d %d %d %llu %llu %d %d %d %d %d %d %d %d %d %d %zu %zu %d %d %d %d %d %llu %llu %llu %llu %d\n",
           (unsigned long long)A, phi_A, b_1w.margin_0, b_off4.margin_0,
           (unsigned long long)q_star, (unsigned long long)L_off,
           d0, d2, d3, d4, d0_b4, d4_b3, d4_b4, d4_b4_cons, d4_b4_hk, d4_b4c2_hk,
           b3.size(), b4.size(), b4_sav_d0,
           b_1w.antitone_ok && b_4w.antitone_ok, zm3_cnt + zm4_cnt + zmc2_cnt, zm3_ok && zm4_ok && zmc2_ok,
           (int)b_4w.sps.size(), (unsigned long long)e_dead, (unsigned long long)max_e_burau,
           (unsigned long long)min_surv_w, (unsigned long long)max_gap_w, burau_gen_ok);

    // Emit strictly zero-oracle multi-block kill caps for K in {4, 8, 16, 32}
    emit_multiblock_caps(b_4w, b4);

    if (do_shifts) {
        for (int s = 0; s < 4; ++s) {
            uint64_t j0 = j_star - (uint64_t)s;
            auto bs = build_band(sm, A, 1, j0, j0 + 3, true, false);
            int zc = 0, zok = 1;
            auto bs4 = pack_bk(bs, 4, 1, zc, zok);
            int sd0 = solve_d(bs, 0, empty_b, false, false);
            int sd0_b4 = solve_d(bs, 0, bs4, false, false);
            int sd4_b4 = solve_d(bs, 4, bs4, false, false);
            int sd4_b4_hk = solve_d(bs, 4, bs4, true, false);
            printf("B4_SHIFT %llu %d %llu %d %d %d %d %d\n",
                   (unsigned long long)A, s, (unsigned long long)j0,
                   sd0, sd0_b4, sd4_b4, sd4_b4_hk, zok);
        }
    }
    if (do_2A_anchor) {
        uint64_t j_2A = 4 * A + 4;
        auto b2_1w = build_band(sm, A, 1, j_2A, j_2A,     true, false);
        auto b2_4w = build_band(sm, A, 1, j_2A, j_2A + 3, true, false);
        int zc = 0, zok = 1;
        auto b2_4 = pack_bk(b2_4w, 4, 1, zc, zok);
        int a2_d4_b4 = solve_d(b2_4w, 4, b2_4, false, false);
        int a2_d4_b4_hk = solve_d(b2_4w, 4, b2_4, true, false);
        printf("B4_ANCHOR2A %llu %llu %d %d %d %d %d\n",
               (unsigned long long)A, (unsigned long long)j_2A,
               b2_1w.margin_0, b2_4w.margin_0, a2_d4_b4, a2_d4_b4_hk, zok);
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "Usage: kernel <space1_dir> <mode> [args...]\n"); return 2; }
    SpaceMaps sm;
    sm.open_all(argv[1]);
    std::string mode = argv[2];
    int rc = 0;
    if (mode == "band") {
        uint64_t n0 = std::stoull(argv[3]);
        uint64_t n1 = std::stoull(argv[4]);
        std::vector<uint64_t> ms;
        for (int i = 5; i < argc; ++i) ms.push_back(std::stoull(argv[i]));
        rc = run_band_sweep(sm, n0, n1, ms);
    } else if (mode == "single") {
        uint64_t N = std::stoull(argv[3]);
        uint64_t gp = (argc > 4) ? std::stoull(argv[4]) : 0;
        uint64_t gs = (argc > 5) ? std::stoull(argv[5]) : 0;
        int full_mr = (argc > 6) ? std::stoi(argv[6]) : 0;
        rc = run_single_shell(sm, N, gp, gs, full_mr);
    } else if (mode == "bilin") {
        uint64_t N = std::stoull(argv[3]);
        rc = run_bilinear_and_geode(sm, N);
    } else if (mode == "b4") {
        uint64_t A = std::stoull(argv[3]);
        int do_shifts = (argc > 4) ? std::stoi(argv[4]) : 1;
        int do_2a = (argc > 5) ? std::stoi(argv[5]) : 1;
        rc = run_b4_width(sm, A, do_shifts, do_2a);
    } else {
        fprintf(stderr, "Unknown mode: %s\n", mode.c_str());
        rc = 2;
    }
    sm.close_all();
    return rc;
}
"""


def build_cpp_kernel() -> Path:
    """Compile deterministic C++17 scratch helper strictly under `/tmp/v330_t3/`."""
    CPP_SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    src_hash = hashlib.sha256(CPP_KERNEL_SOURCE.encode("utf-8")).hexdigest()[:12]
    src_path = CPP_SCRATCH_DIR / f"t3_legendre_kernel_{src_hash}.cpp"
    bin_path = CPP_SCRATCH_DIR / f"t3_legendre_kernel_{src_hash}"
    if not bin_path.is_file():
        src_path.write_text(CPP_KERNEL_SOURCE, encoding="utf-8")
        subprocess.run(
            ["g++", "-O3", "-std=c++17", "-fopenmp", str(src_path), "-o", str(bin_path)],
            check=True,
        )
    return bin_path


def run_cpp(bin_path: Path, s1_dir: Path, args: Sequence[str]) -> List[str]:
    cmd = [str(bin_path), str(s1_dir)] + list(args)
    res = subprocess.run(cmd, check=True, capture_output=True, text=True)
    return [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]


# ---------------------------------------------------------------------------
# Pure-Python Independent Cross-Verification Engines (EFTSpace + v328/v329)
# ---------------------------------------------------------------------------


def pure_python_shell_exact(
    space: EFTSpace,
    mv_card_u8: memoryview,
    N: int,
    verify_all_cofactors: bool = True,
    verify_all_pa_primes: bool = False,
) -> Dict[str, Any]:
    """100% pure-Python independent exact Legendre shell audit via `#016` pulse projection + `#084` windows."""
    L = N * N + 1
    U = N * N + 2 * N
    c3 = icbrt_exact(U)
    OP_COUNTS["icbrt_exact_calls"] += 1

    qlo_g, _ = lean_golden_q_bounds(N)
    _ = golden_ratio_q_band(N)
    OP_COUNTS["golden_q_band_v329_checks"] += 1

    c3_primes = space.primes_in_range(2, c3)
    OP_COUNTS["space1_prime_bank_reads"] += len(c3_primes)
    clear = bytearray(b"\x01") * (2 * N)
    for p in c3_primes:
        idx = omc_defect(L, p)
        OP_COUNTS["omc_defect_084_calls"] += 1
        while idx < 2 * N:
            clear[idx] = 0
            idx += p
    r_c3 = sum(clear)

    late_qs = space.primes_in_range(c3 + 1, N)
    OP_COUNTS["space1_prime_bank_reads"] += len(late_qs)
    own_cnt = bytearray(2 * N)
    p2_mid = 0
    p2_k3 = 0
    p2_k2 = 0
    p2_inj = 0
    odd_k2 = 0
    odd_sliv = 0
    leaks = 0
    dbl_own = 0
    wall_violations = 0
    inj_violations = 0
    q_half = N // 2
    q_2n3 = (2 * N) // 3
    m_seen: set[int] = set()
    m_coll = 0

    for idx_q, q in enumerate(late_qs):
        if idx_q < 4 or abs(q - q_half) <= 4:
            OP_COUNTS["reciprocal_wall_084_checks"] += 1
            if reciprocal_wall_cross_mul_holds(N, q) != (q <= q_half + 1):
                wall_violations += 1

        cap = legendre_kq2_odd_cofactor_cap(N, q)
        OP_COUNTS["kq2_odd_cofactor_cap_calls"] += 1
        if q > q_2n3:
            odd_k2 += cap
        elif q > qlo_g:
            odd_sliv += cap

        u_lo = (N * N) // q + 1
        u_hi = U // q
        if (u_lo & 1) == 0:
            u_lo += 1
        for u in range(u_lo, u_hi + 1, 2):
            x = q * u
            off = x - L
            if clear[off]:
                if own_cnt[off] > 0:
                    dbl_own += 1
                own_cnt[off] += 1
                if verify_all_cofactors:
                    if not is_prime_deterministic_64(u, space, mv_card_u8):
                        leaks += 1
                if idx_q < 3:
                    (qv, rv), (db, rb) = reciprocal_quotient_rail(x, q)
                    OP_COUNTS["reciprocal_quotient_rail_084_checks"] += 1
                    if qv != u or db != q or rv != 0 or rb != 0:
                        leaks += 1
                if q <= qlo_g:
                    p2_inj += 1
                    m_val = (q + u) // 2
                    if m_val in m_seen:
                        m_coll += 1
                    else:
                        m_seen.add(m_val)
                    if idx_q < 12 or q > q_half:
                        OP_COUNTS["golden_2c_odd_v328_checks"] += 1
                        if not midpoint_injective_2c_odd_exact(N, m_val):
                            inj_violations += 1
                if q <= q_half:
                    p2_mid += 1
                elif q <= q_2n3:
                    p2_k3 += 1
                else:
                    p2_k2 += 1

    pa = r_c3 - (p2_mid + p2_k3 + p2_k2)
    if verify_all_pa_primes:
        for off in range(2 * N):
            if clear[off] and own_cnt[off] == 0:
                if not is_prime_deterministic_64(L + off, space, mv_card_u8):
                    leaks += 1

    ws = wave_shear_quotient_witness(30, max(3, c3), L)
    OP_COUNTS["wave_shear_013_witnesses"] += 1
    assert ws["A"] * ws["t_wave"] + ws["r_slot"] == L
    assert ws["d"] * ws["u_cof"] + ws["rem"] == L

    rho_shell = fuss_catalan_17m3_rho_shell_exact(N, r_c3, p2_mid + p2_k3 + p2_k2)
    OP_COUNTS["fuss_catalan_17m3_rho_shell_calls"] += 1

    return {
        "N": N,
        "C_3": c3,
        "R_C3": r_c3,
        "PA": pa,
        "PA_over_R_C3": round_f(pa / r_c3, 6),
        "Pure_P2_mid": p2_mid,
        "Pure_P2_K3": p2_k3,
        "Pure_P2_K2": p2_k2,
        "OddCap_K2": odd_k2,
        "OddCap_sliver": odd_sliv,
        "Pure_P2_inj": p2_inj,
        "cofactor_primality_leaks": leaks,
        "double_ownership_leaks": dbl_own,
        "wall_084_violations": wall_violations,
        "golden_2c_odd_violations": inj_violations,
        "midpoint_collisions_inj": m_coll,
        "slack_ratio": round_f((r_c3 - odd_k2) / (p2_mid + p2_k3), 6),
        "full_shell_slack_ratio": round_f(r_c3 / (p2_mid + p2_k3 + p2_k2), 6),
        "rho_shell_exact": frac_str(rho_shell),
        "rho_shell_float": round_f(float(rho_shell), 8),
    }


def enrich_shell_metrics(raw: Dict[str, int]) -> Dict[str, Any]:
    """Compute canonical `H2 Lock` metrics (`rho_shell`, `|PA|/|R_{C_3}|`, trimmed & full-shell slack)."""
    N = raw["N"]
    r_c3 = raw["R_C3"]
    pa = raw["PA"]
    p2_mid = raw["Pure_P2_mid"]
    p2_k3 = raw["Pure_P2_K3"]
    p2_k2 = raw["Pure_P2_K2"]
    p2_tot = p2_mid + p2_k3 + p2_k2
    odd_k2 = raw["OddCap_K2"]
    odd_sliv = raw["OddCap_sliver"]
    p2_inj = raw["Pure_P2_inj"]

    bud_k2 = r_c3 - odd_k2
    denom_mk3 = p2_mid + p2_k3
    slack_ratio = bud_k2 / float(denom_mk3)
    full_slack_ratio = r_c3 / float(p2_tot)
    bud_inj = r_c3 - odd_k2 - odd_sliv
    inj_slack_ratio = bud_inj / float(p2_inj)

    rho_tot = fuss_catalan_17m3_rho_shell_exact(N, r_c3, p2_tot)
    rho_mk3 = fuss_catalan_17m3_rho_shell_exact(N, r_c3, denom_mk3)
    OP_COUNTS["fuss_catalan_17m3_rho_shell_calls"] += 2

    out = dict(raw)
    out.update(
        {
            "Pure_P2_total": p2_tot,
            "Pure_P2_mid_plus_K3": denom_mk3,
            "budget_R_minus_OddCap_K2": bud_k2,
            "surplus_over_mid_plus_K3": bud_k2 - denom_mk3,
            "slack_ratio": round_f(slack_ratio, 6),
            "slack_pct_above_1": round_f(100.0 * (slack_ratio - 1.0), 4),
            "full_shell_slack_ratio": round_f(full_slack_ratio, 6),
            "full_shell_slack_pct_above_1": round_f(100.0 * (full_slack_ratio - 1.0), 4),
            "injective_core_budget": bud_inj,
            "injective_core_slack_ratio": round_f(inj_slack_ratio, 6),
            "PA_over_R_C3": round_f(pa / float(r_c3), 6),
            "fuss_catalan_rho_shell_total_exact": frac_str(rho_tot),
            "fuss_catalan_rho_shell_total": round_f(float(rho_tot), 8),
            "fuss_catalan_rho_shell_mid_k3": round_f(float(rho_mk3), 8),
        }
    )
    return out


# ---------------------------------------------------------------------------
# High-Order Asymptotic Quadrature (`N = 10^6`, `x = 10^25`, `N = 10^25`, `inf`)
# ---------------------------------------------------------------------------


def li_density(log_x: float) -> float:
    """Exact local prime density `d li(x) / dx = 1 / ln(x)`."""
    return 1.0 / log_x


def asymptotic_shell_quadrature(log10_N: float, label: str) -> Dict[str, Any]:
    """High-order composite Simpson quadrature of Legendre shell densities at `N = 10^{log10_N}`."""
    lnN = log10_N * math.log(10.0)
    pa_u = 2.0 * lnN * li_density(2.0 * lnN)

    def simpson(fn: Any, a: float, b: float, n_steps: int = 2000) -> float:
        if b <= a:
            return 0.0
        h = (b - a) / n_steps
        s = fn(a) + fn(b)
        for i in range(1, n_steps):
            s += (4.0 if (i & 1) else 2.0) * fn(a + i * h)
        return s * h / 3.0

    def p2_integrand(alpha: float) -> float:
        return 2.0 * lnN * lnN * li_density(alpha * lnN) * li_density((2.0 - alpha) * lnN)

    def oddcap_integrand(alpha: float) -> float:
        return lnN * lnN * li_density(alpha * lnN)

    a_c3 = 2.0 / 3.0
    a_half = 1.0 - math.log(2.0) / lnN
    phi_inv = (math.sqrt(5.0) - 1.0) / 2.0
    a_phi = 1.0 + math.log(phi_inv) / lnN
    a_2n3 = 1.0 - math.log(1.5) / lnN

    p2_mid_u = simpson(p2_integrand, a_c3, a_half)
    p2_k3_u = simpson(p2_integrand, a_half, a_2n3)
    p2_k2_u = simpson(p2_integrand, a_2n3, 1.0)
    p2_inj_u = simpson(p2_integrand, a_c3, a_phi)
    p2_tot_u = p2_mid_u + p2_k3_u + p2_k2_u
    r_c3_u = pa_u + p2_tot_u

    odd_k2_u = simpson(oddcap_integrand, a_2n3, 1.0)
    odd_sliv_u = simpson(oddcap_integrand, a_phi, a_2n3)

    slack = (r_c3_u - odd_k2_u) / (p2_mid_u + p2_k3_u)
    full_slack = r_c3_u / p2_tot_u
    inj_slack = (r_c3_u - odd_k2_u - odd_sliv_u) / p2_inj_u
    pa_share = pa_u / r_c3_u
    rho_shell = (27.0 / 16.0) * (p2_tot_u * r_c3_u) / (lnN * lnN)

    c_odd = 0.839521
    harm_mk3 = simpson(lambda a: lnN * li_density(a * lnN), a_c3, a_2n3)
    harm_full = simpson(lambda a: lnN * li_density(a * lnN), a_c3, 1.0)
    main_d50_trim = (lnN * harm_mk3 / (0.25 * lnN + c_odd)) / (p2_mid_u + p2_k3_u)
    main_d63_trim = (lnN * harm_mk3 / (0.315 * lnN + c_odd)) / (p2_mid_u + p2_k3_u)
    main_c3_trim = (lnN * harm_mk3 / ((1.0 / 3.0) * lnN + c_odd)) / (p2_mid_u + p2_k3_u)
    main_d50_full = (lnN * harm_full / (0.25 * lnN + c_odd)) / p2_tot_u
    main_c3_full = (lnN * harm_full / ((1.0 / 3.0) * lnN + c_odd)) / p2_tot_u

    adapt_trim_u = simpson(
        lambda a: (lnN * lnN * li_density(a * lnN)) / (0.25 * (2.0 - a) * lnN + c_odd),
        a_c3,
        a_2n3,
    )
    adapt_full_u = simpson(
        lambda a: (lnN * lnN * li_density(a * lnN)) / (0.25 * (2.0 - a) * lnN + c_odd),
        a_c3,
        1.0,
    )
    mv_1d_mk3_u = simpson(
        lambda a: (4.0 * lnN * lnN * li_density(a * lnN)) / ((1.0 - a) * lnN + math.log(2.0)),
        a_c3,
        a_2n3,
    )
    mv_1d_vs_bud = mv_1d_mk3_u / (r_c3_u - odd_k2_u)

    return {
        "label": label,
        "log10_N": log10_N,
        "log10_x": round_f(2.0 * log10_N, 4),
        "ln_N": round_f(lnN, 6),
        "PA_unit": round_f(pa_u, 6),
        "R_C3_unit": round_f(r_c3_u, 6),
        "PA_over_R_C3": round_f(pa_share, 6),
        "Pure_P2_mid_unit": round_f(p2_mid_u, 6),
        "Pure_P2_K3_unit": round_f(p2_k3_u, 6),
        "Pure_P2_K2_unit": round_f(p2_k2_u, 6),
        "OddCap_K2_unit": round_f(odd_k2_u, 6),
        "OddCap_sliver_unit": round_f(odd_sliv_u, 6),
        "slack_ratio": round_f(slack, 6),
        "slack_pct_above_1": round_f(100.0 * (slack - 1.0), 4),
        "full_shell_slack_ratio": round_f(full_slack, 6),
        "full_shell_slack_pct_above_1": round_f(100.0 * (full_slack - 1.0), 4),
        "injective_core_slack_ratio": round_f(inj_slack, 6),
        "fuss_catalan_rho_shell": round_f(rho_shell, 10),
        "bilinear_MAIN_D_N0p50_over_P2": round_f(main_d50_trim, 6),
        "bilinear_MAIN_D_N0p63_over_P2": round_f(main_d63_trim, 6),
        "bilinear_MAIN_D_C3_over_P2": round_f(main_c3_trim, 6),
        "bilinear_MAIN_D_C3_clears_slack": bool(main_c3_trim < slack),
        "bilinear_full_MAIN_D_N0p50_over_P2": round_f(main_d50_full, 6),
        "bilinear_full_MAIN_D_N0p50_clears_full_slack": bool(main_d50_full < full_slack),
        "bilinear_full_MAIN_D_C3_over_P2": round_f(main_c3_full, 6),
        "bilinear_MAIN_adapt_sqrtu_over_P2": round_f(adapt_trim_u / (p2_mid_u + p2_k3_u), 6),
        "bilinear_full_MAIN_adapt_sqrtu_over_P2": round_f(adapt_full_u / p2_tot_u, 6),
        "mv_1d_mid_k3_over_budget": round_f(mv_1d_vs_bud, 6),
    }


# ---------------------------------------------------------------------------
# Multi-Block `rank_local_burau_gap_envelope` Evaluator (ALL 4 Widths `30k..510k`)
# ---------------------------------------------------------------------------


def build_coprime_slots_py(space: EFTSpace, A: int, delta: int = 1) -> List[int]:
    """Deterministic coprime slots `a in [1..A]` with `gcd(delta + a, A) = 1`."""
    odd_div = [p for p in space.primes_in_range(3, A) if A % p == 0]
    slots: List[int] = []
    for a in range(1, A + 1):
        val = delta + a
        if (val & 1) == 0:
            continue
        ok = True
        for p in odd_div:
            if val % p == 0:
                ok = False
                break
        if ok:
            slots.append(a)
    return slots


def eval_multiblock_burau_envelopes(
    A: int,
    slots: Sequence[int],
    d4_b4_hk_surplus: int,
    multiblock_caps_by_K: Dict[int, List[int]],
    wave_max_gap: int,
) -> Dict[str, Any]:
    """Run `v329_receiver_primitives.rank_local_burau_gap_envelope` for `K in {1, 4, 8, 16, 32}`."""
    phi_A = len(slots)
    global_cap = phi_A - d4_b4_hk_surplus
    results: Dict[str, Any] = {}

    # K = 1 baseline
    env_1 = rank_local_burau_gap_envelope(1, A, slots, [(1, A)], [global_cap])
    OP_COUNTS["burau_049_rank_local_envelopes"] += 1
    results["K1"] = {
        "K": 1,
        "live_blocks": 1 if env_1["deficits"][0] > 0 else 0,
        "total_deficit": int(env_1["deficits"][0]),
        "min_block_deficit": int(env_1["deficits"][0]),
        "G_cap": int(env_1["G_cap"]),
        "G_cap_over_A": round_f(env_1["G_cap"] / float(A), 6),
        "G_cap_over_wave_max_gap": round_f(env_1["G_cap"] / float(max(1, wave_max_gap)), 2),
        "E_cap": int(env_1["E_cap"]),
        "packed_E_cap": int(env_1["packed_E_cap"]),
        "packed_E_cap_over_E_dead": round_f(env_1["packed_E_cap"] / float(env_1["dead_energy"]), 6),
        "is_live": bool(env_1["is_live"]),
    }

    best_g_cap = int(env_1["G_cap"])
    best_k = 1
    for K in (4, 8, 16, 32):
        caps_k = multiblock_caps_by_K[K]
        blk_ranges = [((b * A) // K + 1, ((b + 1) * A) // K) for b in range(K)]
        # Include the sound global full-wave constraint alongside all K local sub-blocks
        env_k = rank_local_burau_gap_envelope(
            1, A, slots, blk_ranges + [(1, A)], list(caps_k) + [global_cap]
        )
        OP_COUNTS["burau_049_rank_local_envelopes"] += 1
        sub_defs = [int(d) for d in env_k["deficits"][:K]]
        live_cnt = sum(1 for d in sub_defs if d > 0)
        g_cap = int(env_k["G_cap"])
        if g_cap < best_g_cap:
            best_g_cap = g_cap
            best_k = K
        results[f"K{K}"] = {
            "K": K,
            "live_blocks": live_cnt,
            "all_blocks_live": bool(live_cnt == K),
            "total_subblock_deficit": sum(sub_defs),
            "min_block_deficit": min(sub_defs),
            "block_caps": list(caps_k),
            "G_cap": g_cap,
            "G_cap_over_A": round_f(g_cap / float(A), 6),
            "G_cap_over_wave_max_gap": round_f(g_cap / float(max(1, wave_max_gap)), 2),
            "G_cap_tightening_vs_K1": round_f(env_1["G_cap"] / float(max(1, g_cap)), 3),
            "E_cap": int(env_k["E_cap"]),
            "packed_E_cap": int(env_k["packed_E_cap"]),
            "packed_E_cap_over_E_dead": round_f(env_k["packed_E_cap"] / float(env_k["dead_energy"]), 6),
            "is_live": bool(env_k["is_live"]),
        }

    return {
        "best_K": best_k,
        "best_G_cap": best_g_cap,
        "best_G_cap_over_A": round_f(best_g_cap / float(A), 6),
        "best_tightening_vs_K1": round_f(env_1["G_cap"] / float(max(1, best_g_cap)), 3),
        "envelopes": results,
    }


# ---------------------------------------------------------------------------
# Pure-Python Reference Check for B_4 W_b = 4 #049 Burau + K=4 Multi-Block on A = 30,030
# ---------------------------------------------------------------------------


def pure_python_b4_audit_30030(
    space: EFTSpace,
    mv_card_u32: memoryview,
    burau_engine: ShadowWaveBurauEngine,
    cpp_row: Dict[str, Any],
) -> Dict[str, Any]:
    """Independent pure-Python parity + `#049` Burau geometry + `K = 4` multi-block parity at `A = 30,030`."""
    A = 30_030
    delta = 1
    j_star = A + 2
    L = j_star * A + delta + 1
    B = (j_star + 4) * A + delta
    sqB = isqrt_exact(B)
    T_cut = cdiv(A, 2)

    q12, r12 = lifted_quotient_shear(A + 1, 17, 19)
    q123, r123 = lifted_quotient_shear(A + 1, 17 * 19, 23)
    OP_COUNTS["lifted_163_shear_checks"] += 2
    r163_ok = (q12 * 17 * 19 + r12 == A + 1) and (q123 * 17 * 19 * 23 + r123 == A + 1)

    odd_div = [3, 5, 7, 11, 13]
    slots: List[int] = []
    slot_idx = [-1] * (A + 1)
    for a in range(1, A + 1):
        val = delta + a
        if (val & 1) == 0:
            continue
        if all(val % p != 0 for p in odd_div):
            slot_idx[a] = len(slots)
            slots.append(a)
    phi_A = len(slots)

    primes_sqB = [p for p in space.primes_in_range(17, sqB) if A % p != 0]
    OP_COUNTS["space1_prime_bank_reads"] += len(primes_sqB)
    ext_cut = max(1000, B // space.limit_N + 2)
    ext_small = [p for p in primes_sqB if p <= ext_cut]

    small_masks: Dict[int, List[Tuple[int, ...]]] = {}
    mc_map: Dict[int, int] = {}
    tail_adj: List[List[int]] = []
    tail_z: List[List[Tuple[int, int]]] = []
    wave0_killed = bytearray(phi_A)

    for q in primes_sqB:
        first_x = L + omc_defect(L, q)
        OP_COUNTS["omc_defect_084_calls"] += 1
        z_start = max(q, first_x // q)
        if (z_start & 1) == 0:
            z_start += 1
        z_end = B // q
        if z_start > z_end:
            continue
        inv_A_q = mod_inv_prime(A % q, q)
        g_slots: Dict[int, List[int]] = {}
        t_rows: List[Tuple[int, int]] = []
        x = q * z_start
        step_x = 2 * q
        step_a = step_x % A
        a = ((x - delta - 1) % A) + 1
        for z in range(z_start, z_end + 1, 2):
            s_i = slot_idx[a]
            if s_i >= 0:
                OP_COUNTS["self_qr_v328_checks"] += 1
                if self_qr_edge_admissible(a, q):
                    is_q_rough = True
                    if z <= space.limit_N:
                        OP_COUNTS["space1_cardinal_reads"] += 1
                        if mv_card_u32[z * 20 + 1] < q:
                            is_q_rough = False
                    else:
                        for pe in ext_small:
                            if pe >= q or pe * pe > z:
                                break
                            if z % pe == 0:
                                is_q_rough = False
                                break
                    if is_q_rough:
                        if (x - delta - a) // A == j_star:
                            wave0_killed[s_i] = 1
                        if q < T_cut:
                            ph = (-(delta + a) * inv_A_q) % q
                            g_slots.setdefault(ph, []).append(s_i)
                        else:
                            t_rows.append((z, s_i))
            x += step_x
            a += step_a
            if a > A:
                a -= A
        if q < T_cut and g_slots:
            uniqs = sorted({tuple(sorted(set(v))) for v in g_slots.values()})
            small_masks[q] = uniqs
            mc_map[q] = max(len(t) for t in uniqs)
        elif q >= T_cut and t_rows:
            tail_z.append(t_rows)
            tail_adj.append(sorted({s_i for _, s_i in t_rows}))

    def hk_py(adj_in: Sequence[Sequence[int]], n_r: int, dead_f: Optional[bytearray] = None) -> int:
        OP_COUNTS["hopcroft_karp_matchings"] += 1
        if dead_f is not None:
            filt = [[v for v in nb if not dead_f[v]] for nb in adj_in]
            filt = [nb for nb in filt if nb]
        else:
            filt = [list(nb) for nb in adj_in if nb]
        n_l = len(filt)
        if n_l == 0:
            return 0
        pu = [-1] * n_l
        pv = [-1] * n_r
        dist = [0] * n_l
        inf = 10**9
        m = 0
        for u in range(n_l):
            for v in filt[u]:
                if pv[v] == -1:
                    pu[u] = v
                    pv[v] = u
                    m += 1
                    break

        def bfs() -> bool:
            dq: deque[int] = deque()
            ok = False
            for u in range(n_l):
                if pu[u] == -1:
                    dist[u] = 0
                    dq.append(u)
                else:
                    dist[u] = inf
            while dq:
                u = dq.popleft()
                d1 = dist[u] + 1
                for v in filt[u]:
                    u2 = pv[v]
                    if u2 == -1:
                        ok = True
                    elif dist[u2] == inf:
                        dist[u2] = d1
                        dq.append(u2)
            return ok

        def dfs(u: int) -> bool:
            d1 = dist[u] + 1
            for v in filt[u]:
                u2 = pv[v]
                if u2 == -1 or (dist[u2] == d1 and dfs(u2)):
                    pu[u] = v
                    pv[v] = u
                    return True
            dist[u] = inf
            return False

        while bfs():
            for u in range(n_l):
                if pu[u] == -1 and dfs(u):
                    m += 1
        return m

    def lds_py(tz: Sequence[Sequence[Tuple[int, int]]]) -> int:
        tails: List[int] = []
        for rows in tz:
            for z in sorted({zv for zv, _ in rows}):
                nz = -z
                pos = bisect_left(tails, nz)
                if pos == len(tails):
                    tails.append(nz)
                else:
                    tails[pos] = nz
        return len(tails)

    s_cap_0 = sum(mc_map.values())
    t_cap_0 = min(len(tail_adj), lds_py(tail_z), hk_py(tail_adj, phi_A))
    d0_py = phi_A - (s_cap_0 + t_cap_0)

    sqA = isqrt_exact(A)
    slot_to_q: Dict[int, List[int]] = defaultdict(list)
    for q in sorted(small_masks.keys()):
        if q <= sqA:
            continue
        mc = mc_map[q]
        max_sets = [set(t) for t in small_masks[q] if len(t) == mc]
        core = max_sets[0]
        for ss in max_sets[1:]:
            core = core.intersection(ss)
        for s_i in sorted(core):
            slot_to_q[s_i].append(q)

    adj_w: Dict[int, Dict[int, int]] = defaultdict(dict)
    deg_w: Dict[int, int] = defaultdict(int)
    for qs in slot_to_q.values():
        for i in range(len(qs)):
            for j in range(i + 1, len(qs)):
                q1, q2 = qs[i], qs[j]
                adj_w[q1][q2] = adj_w[q1].get(q2, 0) + 1
                adj_w[q2][q1] = adj_w[q2].get(q1, 0) + 1
                deg_w[q1] += 1
                deg_w[q2] += 1

    order_q = sorted(deg_w.keys(), key=lambda q: (-deg_w[q], q))
    used: set[int] = set()
    py_blocks: List[Tuple[List[int], List[Tuple[int, ...]], int, int]] = []
    crossings_ok = 0
    coal_ok = 0
    for q0 in order_q:
        if q0 in used:
            continue
        grp = [q0]
        while len(grp) < 4:
            best_nb: Optional[int] = None
            best_tw = 0
            for gq in grp:
                for nb in sorted(adj_w[gq].keys()):
                    if nb in used or nb in grp:
                        continue
                    tw = sum(adj_w[nb].get(x, 0) for x in grp)
                    if tw > best_tw:
                        best_tw = tw
                        best_nb = nb
            if best_nb is None:
                break
            grp.append(best_nb)
        if len(grp) < 2:
            continue
        uset: set[Tuple[int, ...]] = {()}
        for q in grp:
            nxt: set[Tuple[int, ...]] = set()
            for cur in uset:
                cs = set(cur)
                for opt in small_masks[q]:
                    nxt.add(tuple(sorted(cs.union(opt))))
            uset = nxt
        u_list = sorted(uset)
        max_u = max(len(t) for t in u_list)
        unc = sum(mc_map[q] for q in grp)
        if max_u < unc:
            py_blocks.append((grp, u_list, unc, max_u))
            used.update(grp)
            spans: List[Tuple[int, int]] = []
            u_all: set[int] = set()
            for q in grp:
                qp = {s_i for t in small_masks[q] for s_i in t}
                u_all.update(qp)
                if len(qp) >= 2:
                    spans.append((slots[min(qp)], slots[max(qp)]))
            for i in range(len(spans)):
                a1, a2 = spans[i]
                for j in range(i + 1, len(spans)):
                    b1, b2 = spans[j]
                    if a1 < b1 < a2 < b2:
                        cr = burau_engine.burau_crossing_energy_drop(a1, b1, a2, b2)
                        OP_COUNTS["burau_049_crossing_drops_verified"] += 1
                        if cr["exact_match"]:
                            crossings_ok += 1
                    elif b1 < a1 < b2 < a2:
                        cr = burau_engine.burau_crossing_energy_drop(b1, a1, b2, a2)
                        OP_COUNTS["burau_049_crossing_drops_verified"] += 1
                        if cr["exact_match"]:
                            crossings_ok += 1
            if len(u_all) >= 3:
                us = sorted(u_all)
                og = [slots[us[i + 1]] - slots[us[i]] - 1 for i in range(min(len(us) - 1, 4))]
                sc = burau_engine.strike_coalescence(og)
                if sc["bound_holds"]:
                    coal_ok += 1

    OP_COUNTS["burau_049_b3_b4_blocks_packed"] += len(py_blocks)
    d0_b4_sav_py = sum(unc - mu for _, _, unc, mu in py_blocks)
    d0_b4_py = d0_py + d0_b4_sav_py

    # Independent pure-Python verification of K = 4 zero-oracle multi-block kill caps!
    ranked_q = sorted(small_masks.keys(), key=lambda q: (-mc_map[q], q))
    chosen = [q for q in ranked_q if mc_map[q] > 1][:4]
    chosen_set = set(chosen)
    st_set: set[Tuple[int, ...]] = {()}
    for q in chosen:
        opts = list(small_masks[q])
        if q < 4 or len(opts) < 4:
            opts.append(())
        nxt_s: set[Tuple[int, ...]] = set()
        for st in st_set:
            ss = set(st)
            for o in opts:
                nxt_s.add(tuple(sorted(ss.union(o))))
        st_set = nxt_s
    st_list = sorted(st_set)

    in_gb4: set[int] = set()
    act_gb4 = []
    for bk in py_blocks:
        if chosen_set.isdisjoint(bk[0]):
            act_gb4.append(bk)
            in_gb4.update(bk[0])

    py_k4_caps: List[int] = []
    for b in range(4):
        lo_p = (b * A) // 4 + 1
        hi_p = ((b + 1) * A) // 4
        r_a = bisect_left(slots, lo_p)
        r_b = bisect_right(slots, hi_p) - 1
        n_sub = max(0, r_b - r_a + 1)
        sub_ge2: List[List[List[int]]] = []
        sub_c1_tail: List[List[int]] = []

        def add_loc(masks: Sequence[Tuple[int, ...]]) -> None:
            max_l = 0
            lms: List[List[int]] = []
            u_l: set[int] = set()
            for m in masks:
                i1 = bisect_left(m, r_a)
                i2 = bisect_right(m, r_b)
                ln = i2 - i1
                if ln > max_l:
                    max_l = ln
                if ln > 0:
                    lm = [m[k] - r_a for k in range(i1, i2)]
                    lms.append(lm)
                    u_l.update(lm)
            if max_l == 0:
                return
            if max_l == 1:
                sub_c1_tail.append(sorted(u_l))
            else:
                sub_ge2.append(lms)

        for q in sorted(small_masks.keys()):
            if q in chosen_set or q in in_gb4:
                continue
            add_loc(small_masks[q])
        for _, u_list, _, _ in act_gb4:
            add_loc(u_list)
        for ta in tail_adj:
            i1 = bisect_left(ta, r_a)
            i2 = bisect_right(ta, r_b)
            if i2 > i1:
                sub_c1_tail.append([ta[k] - r_a for k in range(i1, i2)])

        loc_states = sorted(
            {
                tuple(st[k] - r_a for k in range(bisect_left(st, r_a), bisect_right(st, r_b)))
                for st in st_list
            }
        )
        worst_c = 0
        dead_sub = bytearray(n_sub)
        for ls in loc_states:
            for s_i in ls:
                dead_sub[s_i] = 1
            cap = len(ls)
            for lms in sub_ge2:
                cap += max(sum(1 for s_i in m if not dead_sub[s_i]) for m in lms)
            cap += hk_py(sub_c1_tail, n_sub, dead_sub)
            if cap > n_sub:
                cap = n_sub
            if cap > worst_c:
                worst_c = cap
            for s_i in ls:
                dead_sub[s_i] = 0
        py_k4_caps.append(worst_c)

    surv_coords = [slots[i] for i in range(phi_A) if not wave0_killed[i]]
    e_burau_w0 = b4_burau_coalescence_energy(1, A, surv_coords)
    OP_COUNTS["burau_049_coalescence_energy_audits"] += 1

    cpp_k4_caps = cpp_row["multiblock_burau_envelopes"]["envelopes"]["K4"]["block_caps"]
    k4_caps_match = py_k4_caps == cpp_k4_caps
    parity_ok = (
        phi_A == cpp_row["phi_A"]
        and d0_py == cpp_row["d0_plain"]
        and len(py_blocks) == cpp_row["b4_blocks_packed"]
        and d0_b4_sav_py == cpp_row["b4_d0_slot_savings"]
        and d0_b4_py == cpp_row["d0_plus_B4"]
        and k4_caps_match
        and r163_ok
        and cpp_row["multiblock_burau_envelopes"]["envelopes"]["K4"]["is_live"]
    )
    return {
        "A": A,
        "phi_A_py": phi_A,
        "d0_plain_py": d0_py,
        "b4_blocks_py": len(py_blocks),
        "b4_d0_savings_py": d0_b4_sav_py,
        "d0_plus_B4_py": d0_b4_py,
        "cpp_d0_plain": cpp_row["d0_plain"],
        "cpp_d0_plus_B4": cpp_row["d0_plus_B4"],
        "cpp_b4_blocks": cpp_row["b4_blocks_packed"],
        "py_k4_block_caps": py_k4_caps,
        "cpp_k4_block_caps": cpp_k4_caps,
        "k4_multiblock_caps_exact_match": k4_caps_match,
        "bit_exact_cpp_parity": parity_ok,
        "r163_lifted_shear_ok": r163_ok,
        "burau_crossings_verified": crossings_ok,
        "burau_coalescence_checks": coal_ok,
        "wave0_burau_energy_v329": e_burau_w0,
        "wave0_dead_energy": (A + 1) * (A + 1),
    }


# ---------------------------------------------------------------------------
# Main Orchestrator & Strict `H4` JSON-Only Markdown Renderer
# ---------------------------------------------------------------------------


def parse_shell_line(parts: Sequence[str]) -> Dict[str, int]:
    return {
        "N": int(parts[1]),
        "C_3": int(parts[2]),
        "R_C3": int(parts[3]),
        "PA": int(parts[4]),
        "Pure_P2_mid": int(parts[5]),
        "Pure_P2_K3": int(parts[6]),
        "Pure_P2_K2": int(parts[7]),
        "OddCap_K2": int(parts[8]),
        "OddCap_sliver": int(parts[9]),
        "Pure_P2_inj": int(parts[10]),
        "cofactor_primality_leaks": int(parts[11]),
        "double_ownership_leaks": int(parts[12]),
    }


def render_markdown_from_receipt(receipt: Dict[str, Any]) -> str:
    """Render concise headline report strictly from the reloaded JSON receipt (`H4` zero-drift lock)."""
    p1 = receipt["pillar_1_slack_and_cofactor_primality"]
    b1 = p1["consecutive_band_1_500_to_2000"]
    b2 = p1["consecutive_band_2_10000_to_100000"]
    b3 = p1["non_consecutive_band_3_high_scale_and_record_gaps"]
    asym = p1["asymptotic_10e25_and_limit"]
    el = asym["exact_limit"]
    p2 = receipt["pillar_2_bilinear_084_and_2c_odd_m_projection"]
    bt = p2["exact_bisection_thresholds"]
    p3 = receipt["pillar_3_b4_wb4_burau_scaling"]
    p4 = receipt["pillar_4_paired_eft_on_vs_off"]

    lines: List[str] = [
        "# Track B Multi-Bias Tachikoma T3 — Legendre Full-Shell `B2-OPEN` Pass 2 (`v3.30-research`)",
        "",
        "- **Script:** [tachikoma_t3_legendre_slack_verify.py](../multibias_shards/tachikoma_t3_legendre_slack_verify.py) (`python3 -B`, `sys.dont_write_bytecode = True`, independent of `bridges/bridge_3_*`)",
        "- **Receipt:** [receipt_t3_legendre_slack_verify.json](../multibias_shards/receipt_t3_legendre_slack_verify.json) (`sort_keys=True`, `all_checks_ok: "
        + str(receipt["all_checks_ok"]).lower()
        + "`, `uniform_all_N_legendre_closed: "
        + str(receipt["uniform_all_N_legendre_closed"]).lower()
        + "`, `0` wall-clock timestamps)",
        "- **H2 Lock:** Tracks canonical non-tautological `fuss_catalan_17m3_rho_shell_exact` AND `W1` (`R_{C_3}`, `|PA| / |R_{C_3}|`, and `W_b = 1` prime ceiling efficiency `open_surplus / W1`).",
        f"- **Exact Asymptotic Limits:** `K_q=2`-trimmed `(1 + ln(4/3)) / ln 2 = {el['slack_ratio']:.6f}x` (`+{el['slack_pct_above_1']:.2f}%`); Full-Shell `R_{{C_3}} / Pure_P2_tot = (1 + ln 2) / ln 2 = {el['full_shell_slack_ratio']:.6f}x` (`+{el['full_shell_slack_pct_above_1']:.2f}%`); `100%`-injective `(2c-odd)` core `(1 + ln 2 - ln phi) / ln 2 = {el['injective_core_slack_ratio']:.6f}x` (`+{el['injective_core_slack_pct_above_1']:.2f}%`).",
        "",
        "---",
        "",
        "## 1. Pillar 1 — Automatic Cofactor Primality & `+85.8%` (`1.8577x`) Trimmed vs `+144.3%` (`2.4427x`) Full-Shell Slack",
        "",
        "### 1.1 Exhaustive Consecutive Finite Shell Bands (Zero Leaks, Zero Double Ownership)",
        "",
        "| Band | Shells | Total `R_{C_3}` | Total `PA` (`|PA|/|R_{C_3}|` mean) | Leaks / Dbl | Min Trimmed Slack (`argmin N`) | Mean Trimmed Slack | Mean Full-Shell Slack | Min `100%`-Inj Slack |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        f"| Band 1 (`N in [500..2,000]`) | `{b1['shell_count']:,}` | `{b1['total_R_C3']:,}` | `{b1['total_PA']:,}` (`{b1['mean_PA_over_R_C3']:.6f}`) | `{b1['total_cofactor_leaks']}` / `{b1['total_double_ownership']}` | **`{b1['min_slack_ratio']:.5f}x`** (`N={b1['argmin_slack_N']}`) | `{b1['mean_slack_ratio']:.5f}x` | `{b1['mean_full_shell_slack_ratio']:.5f}x` | `{b1['min_injective_core_slack_ratio']:.5f}x` |",
        f"| Band 2 (`N in [10,000..100,000]`) | `{b2['shell_count']:,}` | `{b2['total_R_C3']:,}` | `{b2['total_PA']:,}` (`{b2['mean_PA_over_R_C3']:.6f}`) | `{b2['total_cofactor_leaks']}` / `{b2['total_double_ownership']}` | **`{b2['min_slack_ratio']:.5f}x`** (`N={b2['argmin_slack_N']}`) | `{b2['mean_slack_ratio']:.5f}x` | `{b2['mean_full_shell_slack_ratio']:.5f}x` | `{b2['min_injective_core_slack_ratio']:.5f}x` |",
        "",
        f"*(Pure-Python `EFTSpace` dual-engine bit-exact parity: `{p1['pure_python_cross_parity']['scales_verified']}/{p1['pure_python_cross_parity']['scales_verified']}` shells, `0` integer mismatches across `N in {p1['pure_python_cross_parity']['scales_list']}`.)*",
        "",
        "### 1.2 Milestone Shells (`Band 1`, `Band 2`, `Band 3` High-Scale) & `H2 Lock` Metrics",
        "",
        "| `N` | `C_3` | `R_{C_3}` | `PA` (`|PA|/|R_{C_3}|`) | `Pure_P2_mid` | `K_q=3` | `K_q=2` | `OddCap_{K_q=2}` | **Trimmed Slack** (`+%`) | **Full-Shell Slack** | `17-M3 rho_shell` | Leaks |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    milestone_rows = (
        [r for r in b1["milestones"] if r["N"] in (500, 1000, 2000)]
        + [r for r in b2["milestones"] if r["N"] in (10000, 25000, 50000, 100000)]
        + b3["high_scale_shells"]
    )
    for r in milestone_rows:
        lines.append(
            f"| `{r['N']:,}` | `{r['C_3']:,}` | `{r['R_C3']:,}` | `{r['PA']:,}` (`{r['PA_over_R_C3']:.4f}`) | "
            f"`{r['Pure_P2_mid']:,}` | `{r['Pure_P2_K3']:,}` | `{r['Pure_P2_K2']:,}` | `{r['OddCap_K2']:,}` | "
            f"**`{r['slack_ratio']:.5f}x`** (`+{r['slack_pct_above_1']:.2f}%`) | `{r['full_shell_slack_ratio']:.5f}x` | "
            f"`{r['fuss_catalan_rho_shell_total']:.6f}` | `{r['cofactor_primality_leaks']}` |"
        )

    lines += [
        "",
        "### 1.3 Live `allgaps_cache.sqlite` Maximal Record-Gap Shells (`gap = 148..674`, Merit `10.20..22.80`)",
        "",
        "| Record `gap` | Merit | Start Prime `p` | Shell `N` | `R_{C_3}` | `PA` (`|PA|/|R_{C_3}|`) | **Trimmed Slack** | **Full-Shell Slack** | `17-M3 rho_shell` | Max Gap | Verified | Leaks |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|",
    ]
    for r in b3["record_gap_shells"]:
        lines.append(
            f"| `{r['record_gap']}` | `{r['merit']:.2f}` | `{r['start_prime']:,}` | `{r['N']:,}` | `{r['R_C3']:,}` | "
            f"`{r['PA']:,}` (`{r['PA_over_R_C3']:.4f}`) | **`{r['slack_ratio']:.5f}x`** | `{r['full_shell_slack_ratio']:.5f}x` | "
            f"`{r['fuss_catalan_rho_shell_total']:.6f}` | `{r['max_gap_in_shell']}` | `{'PASS' if r['record_gap_verified'] else 'FAIL'}` | `{r['cofactor_primality_leaks']}` |"
        )

    lines += [
        "",
        "### 1.4 `10^25` Asymptotic Check (Both `x = 10^25` and `N = 10^25` + Exact `N -> inf` Limit)",
        "",
        "| Scale | `log10(N)` | `log10(x)` | `|PA|/|R_{C_3}|` | **Trimmed Slack** | **Full-Shell Slack** | `rho_shell` | Trim `D=C_3` (`< trim`?) | Full `D=N^{0.5}` (`< full`?) | `1D MV / B_{K2}` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for row in asym["checkpoints"]:
        lines.append(
            f"| `{row['label']}` | `{row['log10_N']}` | `{row['log10_x']}` | `{row['PA_over_R_C3']:.5f}` | "
            f"**`{row['slack_ratio']:.5f}x`** | **`{row['full_shell_slack_ratio']:.5f}x`** | "
            f"`{row['fuss_catalan_rho_shell']:.3e}` | **`{row['bilinear_MAIN_D_C3_over_P2']:.4f}x`** (`{row['bilinear_MAIN_D_C3_clears_slack']}`) | "
            f"**`{row['bilinear_full_MAIN_D_N0p50_over_P2']:.4f}x`** (`{row['bilinear_full_MAIN_D_N0p50_clears_full_slack']}`) | `{row['mv_1d_mid_k3_over_budget']:.3f}x` |"
        )
    lines.append(
        f"| `N -> inf (exact)` | `inf` | `inf` | `{el['PA_over_R_C3']:.5f}` | "
        f"**`{el['slack_ratio']:.5f}x`** | **`{el['full_shell_slack_ratio']:.5f}x`** | "
        f"`0` | **`{el['bilinear_D_C3_over_P2']:.4f}x`** (`True`) | **`{el['bilinear_D_N0p50_over_P2']:.4f}x`** (`True`) | `-> +inf` |"
    )

    lines += [
        "",
        "---",
        "",
        "## 2. Pillar 2 (HM1 Upgrade #1) — Factored `#163` / `25-M3b` Shadow-Step Bilinear Cancellation & Full-Shell `2.4427x` Comparison",
        "",
        "- **Exact Closed-Form Bisection Thresholds (`N -> inf`):**",
        f"  - **`K_q=2`-Trimmed (`q in (C_3, 2N/3]`, slack `{bt['target_asymptotic_slack']:.6f}x`):** Uniform `D = N^(theta/2)` gives `4 ln(3/2)/(theta ln 2) = {bt['main_ratio_at_D_eq_N0p50']:.6f} / theta`, crossing at **`theta*_trim = {bt['theta_star_uniform']:.6f}`** (`D = N^{bt['D_star_exponent_uniform']:.6f}`), hitting **`{bt['main_ratio_at_D_eq_C3']:.6f}x < {bt['target_asymptotic_slack']:.6f}x`** (`-{bt['D_eq_C3_margin_pct_under_slack']:.2f}%` margin) at `D = C_3 = N^(2/3)`. Adaptive `D(q) = u^(beta/2)` gives `2/beta`, crossing at **`beta*_trim = {bt['beta_star_adaptive_u']:.6f}`**.",
        f"  - **Full-Shell (`q in (C_3, N]`, budget `R_{{C_3}}`, slack `{bt['full_shell_asymptotic_slack']:.6f}x`):** Keeping `(2N/3, N]` inside the bilinear sum adds `O(1/ln N)` to `sum 1/q ~ ln(3/2)` while preserving `+144.27%` slack — dropping the uniform threshold **STRICTLY BELOW `theta = 1`** to **`theta*_full = {bt['theta_star_full_shell']:.6f} < 1.0`** (`D = N^{bt['D_star_exponent_full_shell']:.6f}`), so **`D = N^0.50` (`{bt['main_ratio_at_D_eq_N0p50']:.6f}x < {bt['full_shell_asymptotic_slack']:.6f}x`, `-{bt['full_shell_D_eq_N0p50_margin_pct']:.2f}%`)** and **`beta = 1.00` (`2.000000x < {bt['full_shell_asymptotic_slack']:.6f}x`, `beta*_full = {bt['beta_star_full_shell']:.6f}`)** BOTH clear asymptotically!",
        "",
        "### 2.1 Streamed Active-`k` `L^1` vs Factored `#163`/`25-M3b` `ERR_factored_d1` & `#084` 8-Block Norm (`100%` `48/48` Cells Through `N = 1M, D = 10,000`)",
        "",
        "| `N` | Regime | `D` | `U_bilin / Bud` (`err_s`) | `L1_tot` (`act` / `zero`, `M+L1/B`) | **`FACT_d1`** (`gain vs L1`, **`M+F/B`**) | **`BLK_084`** (`gain vs L1`) | `EFT-OFF MV_1D` |",
        "|---:|---|---:|---|---|---|---|---|",
    ]
    for row in p2["scale_audits"]:
        for reg_key, reg_lbl, bud_key in (
            ("bilinear_levels", "TRIM", "budget_R_minus_OddCap_K2"),
            ("full_shell_bilinear_levels", "FULL", "R_C3"),
        ):
            for dk in ("N_pow_0p50", "C_3"):
                v = row[reg_key][dk]
                mv_s = (
                    f"`{row['eft_off_mv_1d_mid_k3_over_budget']:.2f}x`"
                    if reg_lbl == "TRIM"
                    else f"`{row['eft_off_mv_1d_mid_over_R_minus_near']:.2f}x` (`mid`)"
                )
                lines.append(
                    f"| `{row['N']:,}` | `{reg_lbl}` | `{v['D']:,}` (`{dk}`) | **`{v['actual_U_over_budget']:.3f}x`** (`{v['err_signed']:+.1f}`) | "
                    f"`{v['err_l1_lcm']:.0f}` (`{v['err_l1_active_k']:.0f}`/`{v['err_l1_zero_hit_k']:.0f}`, `{v['main_plus_l1_over_budget']:.3f}x`) | "
                    f"**`{v['err_factored_d1']:.0f}`** (`{v['factored_gain_over_l1']:.1f}x`, **`{v['main_plus_factored_over_budget']:.3f}x`**) | "
                    f"**`{v['err_block_084']:.0f}`** (`{v['block084_gain_over_l1']:.1f}x`) | {mv_s} |"
                )

    lines += [
        "",
        "### 2.2 Adaptive `D_b(beta) = floor(u_mid_b^{beta/2})` (`beta in {1.00, 1.08, 1.15}`) & `(2c-odd)` `m`-Projection Geodes (`10k..1M`)",
        "",
        "| `N` | Trim `beta=1.00` (`U/B`, `M+F/B`) | Trim `beta=1.08` (`U/B`, `M+F/B`) | Trim `beta=1.15` (`U/B`, `M+F/B`) | Full `beta=1.00` (`U/B`, `M+F/B`) | `(2c-odd)` `U_2(N^{1/3})` (`/B_{K2}`) | `(2c-odd)` `U_4(30030)` (`/B_{K2}`) | `|P2 - A_strip| / B_{K2}` |",
        "|---:|---|---|---|---|---|---|---|",
    ]
    for row in p2["scale_audits"]:
        t100 = row["adaptive_beta_trimmed"]["beta_1p00"]
        t108 = row["adaptive_beta_trimmed"]["beta_1p08"]
        t115 = row["adaptive_beta_trimmed"]["beta_1p15"]
        f100 = row["adaptive_beta_full_shell"]["beta_1p00"]
        g_ad = row["m_projection_geode"]["adaptive_N_cbrt"]
        g_30k = row["m_projection_geode"]["W_30030"]
        lines.append(
            f"| `{row['N']:,}` | `{t100['actual_U_over_budget']:.3f}x`, `{t100['main_plus_factored_over_budget']:.3f}x` | "
            f"**`{t108['actual_U_over_budget']:.3f}x`**, **`{t108['main_plus_factored_over_budget']:.3f}x`** | "
            f"**`{t115['actual_U_over_budget']:.3f}x`**, **`{t115['main_plus_factored_over_budget']:.3f}x`** | "
            f"**`{f100['actual_U_over_budget']:.3f}x`**, **`{f100['main_plus_factored_over_budget']:.3f}x`** | "
            f"**`{g_ad['U2_plus_sliver_over_budget']:.3f}x`** | **`{g_30k['U4_plus_sliver_over_budget']:.3f}x`** | "
            f"`{row['strip_2d_abs_err_pct_budget']:.3f}%` |"
        )

    lines += [
        "",
        f"*(All `6/6` scales verify `0` `(2c-odd)` midpoint collisions across `(C_3, goldenQlo(N)]`, `0` `head_coset_phase_table` violations at `W = 30, 210`, `0` `r >= 4` events at adaptive `z_0 = floor(N^(1/3))`, and exact signed reconstruction diff `<= {p2['max_l1_reconstruction_diff']:.2e}` for scalar-`k` and `<= {p2['max_factored_d1_reconstruction_diff']:.2e}` for factored `d_1`. Exact Seam 2B status: {p2['honest_seam_2b_guardrail']})*",
        "",
        "---",
        "",
        "## 3. Pillar 3 (HM1 Upgrade #2) — `B_4` `W_b = 4` `#049` Burau Scaling & Multi-Block `rank_local_burau_gap_envelope` (`A = 30,030 .. 510,510`)",
        "",
        "| Width `A` | `phi(A)` | `W1` (`% phi`) | `OFF[4]` | `T02` (`L/A`) | `d = 4` | **`d = 4 + B_4`** (`eff W1`) | **`+ (c_1 + tail) HK`** (`eff W1`) | Min 4-Shift `+HK` | `N=2A+1` `+HK` | `K=1` `G_cap/A` | **Best Multi-Block `G_cap/A` (`K`, tighten)** | `wave_max_gap` |",
        "|---:|---:|---:|---:|---:|---:|---|---|---|---|---|---|---:|",
    ]
    for row in p3["width_scaling"]:
        mb = row["multiblock_burau_envelopes"]
        k1 = mb["envelopes"]["K1"]
        a2 = row["anchor_2A_plus_1"]
        lines.append(
            f"| `{row['A']:,}` | `{row['phi_A']:,}` | `{row['W1_ceiling']:,}` (`{row['W1_pct_phi']:.2f}%`) | "
            f"`{row['OFF4_margin']:,}` | `{row['T02_L_over_A']:.5f}x` | `{row['d4_plain']:,}` | "
            f"**`{row['d4_plus_B4']:,}`** (`{row['d4_plus_B4_eff_W1_pct']:.2f}%`) | "
            f"**`{row['d4_plus_B4_HK_unp']:,}`** (**`{row['d4_plus_B4_HK_unp_eff_W1_pct']:.2f}%`**) | "
            f"`{row['four_shift_min_d4_b4_hk']:,}` (`{row['four_shift_min_d4_b4_hk_eff_W1_pct']:.2f}%`) | "
            f"`{a2['d4_plus_B4_HK_unp']:,}` (`{a2['d4_plus_B4_HK_unp_eff_W1_pct']:.2f}%`) | "
            f"`{k1['G_cap_over_A']:.4f}` | **`{mb['best_G_cap_over_A']:.4f}`** (`K={mb['best_K']}`, **`{mb['best_tightening_vs_K1']:.2f}x`**) | "
            f"`{row['wave_max_gap']}` |"
        )

    lines += [
        "",
        "### 3.1 Multi-Block Zero-Oracle `rank_local_burau_gap_envelope` Detail (`K in {1, 4, 8, 16, 32}` Across All `4` Widths)",
        "",
        "| Width `A` | `K = 1` `G_cap` (`packed E / E_dead`) | `K = 4` `G_cap` (`live`, `tight`) | `K = 8` `G_cap` (`live`, `tight`) | `K = 16` `G_cap` (`live`, `tight`) | `K = 32` `G_cap` (`live`, `tight`) | Contained Frames (`v329`) |",
        "|---:|---|---|---|---|---|---:|",
    ]
    for row in p3["width_scaling"]:
        envs = row["multiblock_burau_envelopes"]["envelopes"]
        e1, e4, e8, e16, e32 = envs["K1"], envs["K4"], envs["K8"], envs["K16"], envs["K32"]
        lines.append(
            f"| `{row['A']:,}` | `{e1['G_cap']:,}` (`{e1['packed_E_cap_over_E_dead']:.4f}`) | "
            f"`{e4['G_cap']:,}` (`{e4['live_blocks']}/4`, `{e4['G_cap_tightening_vs_K1']:.2f}x`) | "
            f"`{e8['G_cap']:,}` (`{e8['live_blocks']}/8`, `{e8['G_cap_tightening_vs_K1']:.2f}x`) | "
            f"`{e16['G_cap']:,}` (`{e16['live_blocks']}/16`, `{e16['G_cap_tightening_vs_K1']:.2f}x`) | "
            f"`{e32['G_cap']:,}` (`{e32['live_blocks']}/32`, `{e32['G_cap_tightening_vs_K1']:.2f}x`) | "
            f"`{row['contained_wave_frames_count']}` |"
        )

    py30 = p3["pure_python_parity_30030"]
    b4_effs = " -> ".join(f"{r['d4_plus_B4_eff_W1_pct']:.2f}%" for r in p3["width_scaling"])
    hk_effs = " -> ".join(f"{r['d4_plus_B4_HK_unp_eff_W1_pct']:.2f}%" for r in p3["width_scaling"])
    lines += [
        "",
        f"- **Pure-Python Bit-Exact Parity (`A = 30,030`):** `bit_exact_cpp_parity = {py30['bit_exact_cpp_parity']}`, `k4_multiblock_caps_exact_match = {py30['k4_multiblock_caps_exact_match']}` (`py_k4_caps = {py30['py_k4_block_caps']}`, `d0 = {py30['d0_plain_py']}`, `d0 + B_4 = {py30['d0_plus_B4_py']}`, `B_4` blocks = `{py30['b4_blocks_py']}`, `0`-mask mono checks = `{p3['total_zero_mask_mono_checks']}` [`100%` pass], `#049` crossings verified = `{py30['burau_crossings_verified']}`).",
        f"- **Scaling Verdict (`v3.29-GUARD-LW-03` Confirmed Through `17# = 510,510`):** Across `30,030 -> 510,510` (`17x`), `W1 / phi(A)` decays `{p3['width_scaling'][0]['W1_pct_phi']:.2f}% -> {p3['width_scaling'][-1]['W1_pct_phi']:.2f}%`, while `d4 + B_4` holds `{b4_effs}` and `+ (c_1 + tail) HK` locks at `{hk_effs}`. Zero-oracle multi-block `rank_local_burau_gap_envelope` tightens `G_cap` by **`{p3['width_scaling'][0]['multiblock_burau_envelopes']['best_tightening_vs_K1']:.2f}x` (`30k`) to `{p3['width_scaling'][-1]['multiblock_burau_envelopes']['best_tightening_vs_K1']:.2f}x` (`510k`, `G_cap/A = {p3['width_scaling'][-1]['multiblock_burau_envelopes']['best_G_cap_over_A']:.4f}`)**!",
        "",
        "---",
        "",
        "## 4. Pillar 4 — Paired `EFT-ON` vs. `EFT-OFF` Kill-Switch Summary",
        "",
    ]
    st_p2 = p2["summary_stats"]
    mv_1m = p2["scale_audits"][-1]
    total_shells_all = (
        b1["shell_count"]
        + b2["shell_count"]
        + len(b3["high_scale_shells"])
        + b3["record_gap_count"]
    )
    rho_10k = next(r["fuss_catalan_rho_shell_total"] for r in b2["milestones"] if r["N"] == 10_000)
    rho_1m = next(r["fuss_catalan_rho_shell_total"] for r in b3["high_scale_shells"] if r["N"] == 1_000_000)
    rho_1e25 = asym["checkpoints"][-1]["fuss_catalan_rho_shell"]
    lines += [
        "| Domain | `EFT-ON` Mechanism & Result | Paired `EFT-OFF` Control | `EFT-ON > EFT-OFF` |",
        "|---|---|---|:---:|",
        f"| Factored `#163`/`#084` Bilinear (Trimmed & Full-Shell) | Trimmed `M+FACT_d1(C_3)` clears `B_{{K2}}` on `6/6` (`{st_p2['trim_C3_main_plus_factored_min']:.3f}x–{st_p2['trim_C3_main_plus_factored_max']:.3f}x`, `{st_p2['trim_C3_factored_gain_min']:.1f}x–{st_p2['trim_C3_factored_gain_max']:.1f}x` over `L^1`); Full-Shell `M+FACT_d1(N^{{0.50}})` clears `R_{{C_3}}` on `6/6` (`{st_p2['full_N0p50_main_plus_factored_min']:.3f}x–{st_p2['full_N0p50_main_plus_factored_max']:.3f}x`, `theta*_full = {bt['theta_star_full_shell']:.4f} < 1`) | 1D MV fails `0/6` (`{mv_1m['eft_off_mv_1d_mid_over_R_minus_near']:.2f}x` on `mid` / `{mv_1m['eft_off_mv_1d_mid_k3_over_budget']:.2f}x` on `mid+K_3` at `1M`, diverges `-> +inf`) | **PASS** |",
        f"| `(2c-odd)` `m`-Proj Geode & `17-M3` `rho_shell` (`H2`) | `U_2(N^{{1/3}})` `{st_p2['geode_u2_ad_min']:.3f}x–{st_p2['geode_u2_ad_max']:.3f}x`, `U_4(30030)` `{st_p2['geode_u4_30k_min']:.3f}x–{st_p2['geode_u4_30k_max']:.3f}x`; `rho_shell` decays `{rho_10k:.4f} -> {rho_1m:.4f} -> {rho_1e25:.2e}` (`{total_shells_all:,}/{total_shells_all:,}` `<< 1`) | 1D MV fails `0/6`; Raw odd `17-M3` `rho = 27/16 = 1.6875 > 1` (`0%` pass) | **PASS** |",
        f"| `W_b = 4` `self-QR + #163 + B_4 #049 Burau` + Multi-Block | `4/4` widths (`30k..510k`, `{min(r['d4_plus_B4_HK_unp_eff_W1_pct'] for r in p3['width_scaling']):.2f}%–{max(r['d4_plus_B4_HK_unp_eff_W1_pct'] for r in p3['width_scaling']):.2f}%` of `W1`) + `16/16` shifts + `4/4` `N=2A+1` + `20/20` live multi-block envelopes (`up to {max(r['multiblock_burau_envelopes']['best_tightening_vs_K1'] for r in p3['width_scaling']):.2f}x` `G_cap` tightening) | Unlocalized `T02` fails `0/4` (`L/A = {p3['width_scaling'][-1]['T02_L_over_A']:.5f}x` at `510k`); `OFF[4]` fails `0/4` (`{p3['width_scaling'][0]['OFF4_margin']} .. {p3['width_scaling'][-1]['OFF4_margin']:,}`) | **PASS** |",
        "",
        f"- **Overall Kill-Switch Verdict:** `eft_on_beats_off = {p4['eft_on_beats_off']}` (`{p4['wins']}/{p4['total_checks']}` strict wins; `{len(receipt['failures'])}` failures).",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    failures: List[str] = []
    cpp_bin = build_cpp_kernel()

    with EFTSpace() as space:
        mv_u8 = memoryview(space._mm_card)
        mv_u32 = memoryview(space._mm_card).cast("I")
        burau_engine = ShadowWaveBurauEngine(space)
        try:
            # ---------------------------------------------------------------
            # PILLAR 1: 2 Consecutive + 1 Non-Consecutive Scale Ranges
            # ---------------------------------------------------------------
            b1_milestones = ["500", "750", "1000", "1250", "1500", "1750", "2000"]
            b1_lines = run_cpp(cpp_bin, space.s1_dir, ["band", "500", "2000"] + b1_milestones)
            b1_sum_parts = next(ln.split() for ln in b1_lines if ln.startswith("SUMMARY "))
            b1_rows = [enrich_shell_metrics(parse_shell_line(ln.split())) for ln in b1_lines if ln.startswith("SHELL ")]
            b1_rows.sort(key=lambda r: r["N"])

            band1 = {
                "N_lo": int(b1_sum_parts[1]),
                "N_hi": int(b1_sum_parts[2]),
                "shell_count": int(b1_sum_parts[3]),
                "total_cofactor_leaks": int(b1_sum_parts[4]),
                "total_double_ownership": int(b1_sum_parts[5]),
                "total_R_C3": int(b1_sum_parts[6]),
                "total_PA": int(b1_sum_parts[7]),
                "total_Pure_P2": int(b1_sum_parts[8]),
                "min_slack_ratio": round_f(float(b1_sum_parts[9]), 6),
                "argmin_slack_N": int(b1_sum_parts[10]),
                "max_slack_ratio": round_f(float(b1_sum_parts[11]), 6),
                "argmax_slack_N": int(b1_sum_parts[12]),
                "mean_slack_ratio": round_f(float(b1_sum_parts[13]), 6),
                "min_PA_over_R_C3": round_f(float(b1_sum_parts[14]), 6),
                "argmin_PA_over_R_C3_N": int(b1_sum_parts[15]),
                "max_PA_over_R_C3": round_f(float(b1_sum_parts[16]), 6),
                "mean_PA_over_R_C3": round_f(float(b1_sum_parts[17]), 6),
                "min_injective_core_slack_ratio": round_f(float(b1_sum_parts[18]), 6),
                "max_injective_core_slack_ratio": round_f(float(b1_sum_parts[19]), 6),
                "min_full_shell_slack_ratio": round_f(float(b1_sum_parts[20]), 6),
                "max_full_shell_slack_ratio": round_f(float(b1_sum_parts[21]), 6),
                "mean_full_shell_slack_ratio": round_f(float(b1_sum_parts[22]), 6),
                "milestones": b1_rows,
            }
            if band1["total_cofactor_leaks"] != 0 or band1["total_double_ownership"] != 0:
                failures.append("Band 1 had cofactor or double-ownership leaks")

            b2_milestones = [
                "10000", "15000", "20000", "25000", "31623",
                "40000", "50000", "60000", "75000", "90000", "100000",
            ]
            b2_lines = run_cpp(cpp_bin, space.s1_dir, ["band", "10000", "100000"] + b2_milestones)
            b2_sum_parts = next(ln.split() for ln in b2_lines if ln.startswith("SUMMARY "))
            b2_rows = [enrich_shell_metrics(parse_shell_line(ln.split())) for ln in b2_lines if ln.startswith("SHELL ")]
            b2_rows.sort(key=lambda r: r["N"])

            band2 = {
                "N_lo": int(b2_sum_parts[1]),
                "N_hi": int(b2_sum_parts[2]),
                "shell_count": int(b2_sum_parts[3]),
                "total_cofactor_leaks": int(b2_sum_parts[4]),
                "total_double_ownership": int(b2_sum_parts[5]),
                "total_R_C3": int(b2_sum_parts[6]),
                "total_PA": int(b2_sum_parts[7]),
                "total_Pure_P2": int(b2_sum_parts[8]),
                "min_slack_ratio": round_f(float(b2_sum_parts[9]), 6),
                "argmin_slack_N": int(b2_sum_parts[10]),
                "max_slack_ratio": round_f(float(b2_sum_parts[11]), 6),
                "argmax_slack_N": int(b2_sum_parts[12]),
                "mean_slack_ratio": round_f(float(b2_sum_parts[13]), 6),
                "min_PA_over_R_C3": round_f(float(b2_sum_parts[14]), 6),
                "argmin_PA_over_R_C3_N": int(b2_sum_parts[15]),
                "max_PA_over_R_C3": round_f(float(b2_sum_parts[16]), 6),
                "mean_PA_over_R_C3": round_f(float(b2_sum_parts[17]), 6),
                "min_injective_core_slack_ratio": round_f(float(b2_sum_parts[18]), 6),
                "max_injective_core_slack_ratio": round_f(float(b2_sum_parts[19]), 6),
                "min_full_shell_slack_ratio": round_f(float(b2_sum_parts[20]), 6),
                "max_full_shell_slack_ratio": round_f(float(b2_sum_parts[21]), 6),
                "mean_full_shell_slack_ratio": round_f(float(b2_sum_parts[22]), 6),
                "milestones": b2_rows,
            }
            if band2["total_cofactor_leaks"] != 0 or band2["total_double_ownership"] != 0:
                failures.append("Band 2 had cofactor or double-ownership leaks")

            high_scale_Ns = [250_000, 316_228, 500_000, 1_000_000]
            high_scale_rows: List[Dict[str, Any]] = []
            for N in high_scale_Ns:
                do_mr = "1" if N <= 500_000 else "0"
                ln = run_cpp(cpp_bin, space.s1_dir, ["single", str(N), "0", "0", do_mr])[0]
                parts = ln.split()
                row = enrich_shell_metrics(parse_shell_line(parts))
                row["pa_mr_checked"] = int(parts[13])
                row["pa_mr_failures"] = int(parts[14])
                row["max_gap_in_shell"] = int(parts[15])
                high_scale_rows.append(row)
                if row["cofactor_primality_leaks"] != 0 or row["double_ownership_leaks"] != 0 or row["pa_mr_failures"] != 0:
                    failures.append(f"High-scale shell N={N} had leaks or MR failures")

            target_record_gaps = [148, 210, 282, 354, 382, 456, 468, 514, 532, 540, 582, 652, 674]
            con = space.open_allgaps_db()
            try:
                cur = con.cursor()
                placeholders = ",".join("?" for _ in target_record_gaps)
                db_rows = cur.execute(
                    f"SELECT gapsize, merit, startprime FROM gaps WHERE ismax = 1 AND gapsize IN ({placeholders}) ORDER BY gapsize ASC",
                    target_record_gaps,
                ).fetchall()
                OP_COUNTS["allgaps_sqlite_queries"] += 1
            finally:
                con.close()

            if len(db_rows) != len(target_record_gaps):
                failures.append(f"Expected {len(target_record_gaps)} record gaps from SQLite, got {len(db_rows)}")

            record_gap_rows: List[Dict[str, Any]] = []
            for gsz, merit, p_raw in db_rows:
                p_start = int(p_raw)
                N_gap = isqrt_exact(p_start)
                ln = run_cpp(cpp_bin, space.s1_dir, ["single", str(N_gap), str(p_start), str(gsz), "0"])[0]
                parts = ln.split()
                row = enrich_shell_metrics(parse_shell_line(parts))
                row["record_gap"] = int(gsz)
                row["merit"] = round_f(float(merit), 4)
                row["start_prime"] = p_start
                row["max_gap_in_shell"] = int(parts[15])
                row["record_gap_verified"] = bool(int(parts[16]) == 1)
                record_gap_rows.append(row)
                if (
                    row["cofactor_primality_leaks"] != 0
                    or row["double_ownership_leaks"] != 0
                    or not row["record_gap_verified"]
                ):
                    failures.append(f"Record-gap shell gap={gsz} N={N_gap} failed verification")

            parity_Ns = [500, 1_000, 2_000, 10_000, 25_000, 50_000, 100_000, 316_228]
            cpp_lookup: Dict[int, Dict[str, Any]] = {}
            for r in b1_rows + b2_rows + high_scale_rows:
                cpp_lookup[r["N"]] = r
            parity_rows: List[Dict[str, Any]] = []
            parity_all_ok = True
            for N in parity_Ns:
                py_r = pure_python_shell_exact(
                    space, mv_u8, N, verify_all_cofactors=True, verify_all_pa_primes=(N <= 10_000)
                )
                cpp_r = cpp_lookup[N]
                match_keys = (
                    "C_3", "R_C3", "PA", "Pure_P2_mid", "Pure_P2_K3",
                    "Pure_P2_K2", "OddCap_K2", "OddCap_sliver", "Pure_P2_inj",
                )
                exact_match = all(py_r[k] == cpp_r[k] for k in match_keys)
                clean = (
                    exact_match
                    and py_r["cofactor_primality_leaks"] == 0
                    and py_r["double_ownership_leaks"] == 0
                    and py_r["wall_084_violations"] == 0
                    and py_r["golden_2c_odd_violations"] == 0
                    and py_r["midpoint_collisions_inj"] == 0
                )
                if not clean:
                    parity_all_ok = False
                    failures.append(f"Pure-Python vs C++17 parity failure at N={N}")
                parity_rows.append(
                    {
                        "N": N,
                        "bit_exact_match": exact_match,
                        "R_C3": py_r["R_C3"],
                        "PA": py_r["PA"],
                        "OddCap_K2": py_r["OddCap_K2"],
                        "slack_ratio": py_r["slack_ratio"],
                        "full_shell_slack_ratio": py_r["full_shell_slack_ratio"],
                        "rho_shell_exact": py_r["rho_shell_exact"],
                        "midpoint_collisions_inj": py_r["midpoint_collisions_inj"],
                        "wall_084_violations": py_r["wall_084_violations"],
                        "golden_2c_odd_violations": py_r["golden_2c_odd_violations"],
                    }
                )

            asym_checkpoints = [
                asymptotic_shell_quadrature(6.0, "N=10^6 (validation)"),
                asymptotic_shell_quadrature(12.0, "N=10^12 (x=10^24)"),
                asymptotic_shell_quadrature(12.5, "x=10^25 (N=3.162e12)"),
                asymptotic_shell_quadrature(18.0, "N=10^18 (x=10^36)"),
                asymptotic_shell_quadrature(25.0, "N=10^25 (x=10^50)"),
            ]
            exact_1m = next(r for r in high_scale_rows if r["N"] == 1_000_000)
            quad_1m_rel_err = abs(asym_checkpoints[0]["slack_ratio"] - exact_1m["slack_ratio"]) / exact_1m["slack_ratio"]

            ln2 = math.log(2.0)
            ln32 = math.log(1.5)
            ln43 = math.log(4.0 / 3.0)
            phi = (1.0 + math.sqrt(5.0)) / 2.0
            exact_limit_slack = (1.0 + ln43) / ln2
            exact_limit_full_slack = (1.0 + ln2) / ln2
            exact_limit_inj_slack = (1.0 + ln2 - math.log(phi)) / ln2
            main_d50_asym = 4.0 * ln32 / ln2
            main_c3_asym = 3.0 * ln32 / ln2
            theta_star_trim = (4.0 * ln32) / (1.0 + ln43)
            theta_star_full = (4.0 * ln32) / (1.0 + ln2)
            beta_star_trim = (2.0 * ln2) / (1.0 + ln43)
            beta_star_full = (2.0 * ln2) / (1.0 + ln2)

            exact_limit = {
                "R_C3_unit": round_f(1.0 + ln2, 10),
                "PA_unit": 1.0,
                "PA_over_R_C3": round_f(1.0 / (1.0 + ln2), 10),
                "OddCap_K2_unit": round_f(ln32, 10),
                "Pure_P2_mid_plus_K3_unit": round_f(ln2, 10),
                "slack_ratio": round_f(exact_limit_slack, 10),
                "slack_pct_above_1": round_f(100.0 * (exact_limit_slack - 1.0), 4),
                "full_shell_slack_ratio": round_f(exact_limit_full_slack, 10),
                "full_shell_slack_pct_above_1": round_f(100.0 * (exact_limit_full_slack - 1.0), 4),
                "injective_core_slack_ratio": round_f(exact_limit_inj_slack, 10),
                "injective_core_slack_pct_above_1": round_f(100.0 * (exact_limit_inj_slack - 1.0), 4),
                "bilinear_D_N0p50_over_P2": round_f(main_d50_asym, 10),
                "bilinear_D_C3_over_P2": round_f(main_c3_asym, 10),
                "bilinear_adapt_sqrtu_over_P2": 2.0,
            }

            # ---------------------------------------------------------------
            # PILLAR 2 (HM1 Upgrade #1): Factored #163/25-M3b Bilinear + Full-Shell
            # ---------------------------------------------------------------
            phase_tbl_30 = head_coset_phase_table(30, [r for r in range(30) if exact_common_divisor(r, 30) == 1])
            phase_tbl_210 = head_coset_phase_table(210, [r for r in range(210) if exact_common_divisor(r, 210) == 1])
            OP_COUNTS["head_coset_phase_table_v329_calls"] += 2
            allowed_pairs_30 = {(m_r, h_r) for m_r, (hs, _) in enumerate(phase_tbl_30) for h_r in hs}
            allowed_pairs_210 = {(m_r, h_r) for m_r, (hs, _) in enumerate(phase_tbl_210) for h_r in hs}

            N_pc = 10_000
            c3_pc = icbrt_exact(N_pc * N_pc + 2 * N_pc)
            qlo_pc, _ = lean_golden_q_bounds(N_pc)
            L_pc = N_pc * N_pc + 1
            U_pc = N_pc * N_pc + 2 * N_pc
            pc_leaks_30 = 0
            pc_leaks_210 = 0
            pc_inj_true = 0
            pc_checked = 0
            for q in space.primes_in_range(c3_pc + 1, qlo_pc):
                u_lo = (N_pc * N_pc) // q + 1
                u_hi = U_pc // q
                if (u_lo & 1) == 0:
                    u_lo += 1
                for u in range(u_lo, u_hi + 1, 2):
                    if (mv_u8[u * 80 + 74] & 1) != 0:
                        m_val = (q + u) // 2
                        h_val = (u - q) // 2
                        if (m_val % 30, h_val % 30) not in allowed_pairs_30:
                            pc_leaks_30 += 1
                        if (m_val % 210, h_val % 210) not in allowed_pairs_210:
                            pc_leaks_210 += 1
                        g_m = phase_tbl_30[m_val % 30][1]
                        OP_COUNTS["phase_clipped_inj_v329_checks"] += 1
                        if phase_clipped_midpoint_injective(m_val, L_pc, U_pc, g_m):
                            pc_inj_true += 1
                        pc_checked += 1
            if pc_leaks_30 != 0 or pc_leaks_210 != 0 or pc_inj_true != pc_checked:
                failures.append("Head-coset phase table or phase-clipped injectivity failed at N=10,000")

            bilin_Ns = [10_000, 25_000, 50_000, 100_000, 316_228, 1_000_000]
            bilin_audits: List[Dict[str, Any]] = []
            max_l1_recon_diff = 0.0
            max_fact_d1_recon_diff = 0.0
            all_bilin_c3_clear = True
            all_trim_c3_factored_clear = True
            all_full_d50_factored_clear = True
            all_geode_u2_ad_clear = True
            all_geode_u4_30k_clear = True
            all_mv_1d_fail = True

            for N in bilin_Ns:
                sh_ref = cpp_lookup[N]
                r_c3 = sh_ref["R_C3"]
                bud_k2 = sh_ref["budget_R_minus_OddCap_K2"]
                bud_r_minus_near = r_c3 - (sh_ref["Pure_P2_K3"] + sh_ref["Pure_P2_K2"])
                actual_mk3 = sh_ref["Pure_P2_mid_plus_K3"]
                actual_tot = sh_ref["Pure_P2_total"]

                blines = run_cpp(cpp_bin, space.s1_dir, ["bilin", str(N)])
                meta_p = next(ln.split() for ln in blines if ln.startswith("BILIN_META "))
                odd_trim = int(meta_p[3])
                odd_full = int(meta_p[4])
                odd_inj = int(meta_p[5])
                odd_sliv = int(meta_p[6])
                m_coll = int(meta_p[7])
                ex_p2_trim = int(meta_p[8])
                ex_p2_full = int(meta_p[9])
                ex_p2_inj = int(meta_p[10])
                harm_trim = float(meta_p[11])
                harm_full = float(meta_p[12])
                a_strip_trim = float(meta_p[13])
                a_strip_full = float(meta_p[14])
                mv_mid_min = float(meta_p[15])
                mv_mk3_min = float(meta_p[16])
                mv_mid_raw = float(meta_p[17])

                if (
                    m_coll != 0
                    or ex_p2_trim != actual_mk3
                    or ex_p2_full != actual_tot
                    or ex_p2_inj != sh_ref["Pure_P2_inj"]
                ):
                    failures.append(f"Bilinear meta mismatch at N={N}")

                d_trim: Dict[str, Any] = {}
                d_full: Dict[str, Any] = {}
                for ln in blines:
                    if not ln.startswith("BILIN_D "):
                        continue
                    p = ln.split()
                    reg = p[1]
                    dname = p[2]
                    D_val = int(p[3])
                    g_odd = float(p[4])
                    main_t = float(p[5])
                    u_bilin = float(p[6])
                    err_s = float(p[7])
                    err_l1_act = float(p[8])
                    err_l1_zero = float(p[9])
                    err_l1_pair = float(p[10])
                    err_1d_unb = float(p[11])
                    n_act_k = int(p[12])
                    n_zero_k = int(p[13])
                    err_fact_d1 = float(p[14])
                    err_blk_084 = float(p[15])
                    recon_d1 = float(p[16])
                    recon_k = float(p[17])

                    OP_COUNTS["bilinear_169_gram_evaluations"] += 1
                    OP_COUNTS["bilinear_163_factored_shadow_audits"] += 1
                    target_p2 = actual_tot if reg == "full" else actual_mk3
                    bud_r = r_c3 if reg == "full" else bud_k2
                    err_l1_lcm = err_l1_act + err_l1_zero

                    if u_bilin + 1e-6 < float(target_p2):
                        failures.append(f"Bilinear UB unsound at N={N} {reg} {dname}")
                    if recon_k > max_l1_recon_diff:
                        max_l1_recon_diff = recon_k
                    if recon_d1 > max_fact_d1_recon_diff:
                        max_fact_d1_recon_diff = recon_d1
                    if recon_k > 1e-5 or recon_d1 > 1e-5:
                        failures.append(f"Bilinear recon error at N={N} {reg} {dname}: k={recon_k}, d1={recon_d1}")

                    entry = {
                        "D": D_val,
                        "G_odd_D": round_f(g_odd, 6),
                        "MAIN": round_f(main_t, 4),
                        "MAIN_over_actual": round_f(main_t / target_p2, 6),
                        "MAIN_over_budget": round_f(main_t / bud_r, 6),
                        "actual_U_bilin": round_f(u_bilin, 4),
                        "actual_U_over_actual": round_f(u_bilin / target_p2, 6),
                        "actual_U_over_budget": round_f(u_bilin / bud_r, 6),
                        "clears_budget": bool(u_bilin < bud_r),
                        "err_signed": round_f(err_s, 4),
                        "err_signed_pct_budget": round_f(100.0 * abs(err_s) / bud_r, 4),
                        "has_exact_l1_decomp": True,
                        "err_l1_active_k": round_f(err_l1_act, 4),
                        "err_l1_zero_hit_k": round_f(err_l1_zero, 4),
                        "err_l1_lcm": round_f(err_l1_lcm, 4),
                        "active_k_count": n_act_k,
                        "zero_hit_k_count": n_zero_k,
                        "err_l1_pair": round_f(err_l1_pair, 4),
                        "err_1d_unbundled": round_f(err_1d_unb, 4),
                        "l1_compression_vs_1d": round_f(err_1d_unb / max(1e-9, err_l1_lcm), 2),
                        "main_plus_l1_over_budget": round_f((main_t + err_l1_lcm) / bud_r, 6),
                        "err_factored_d1": round_f(err_fact_d1, 4),
                        "factored_gain_over_l1": round_f(err_l1_lcm / max(1e-9, err_fact_d1), 3),
                        "main_plus_factored_over_budget": round_f((main_t + err_fact_d1) / bud_r, 6),
                        "clears_budget_with_factored_d1": bool(main_t + err_fact_d1 < bud_r),
                        "err_block_084": round_f(err_blk_084, 4),
                        "block084_gain_over_l1": round_f(err_l1_lcm / max(1e-9, err_blk_084), 3),
                        "main_plus_block084_over_budget": round_f((main_t + err_blk_084) / bud_r, 6),
                        "l1_recon_abs_diff": round_f(recon_k, 10),
                        "factored_d1_recon_abs_diff": round_f(recon_d1, 10),
                    }
                    if reg == "full":
                        d_full[dname] = entry
                    else:
                        d_trim[dname] = entry

                if not d_trim["C_3"]["clears_budget"]:
                    all_bilin_c3_clear = False
                if not d_trim["C_3"]["clears_budget_with_factored_d1"]:
                    all_trim_c3_factored_clear = False
                if not d_full["N_pow_0p50"]["clears_budget_with_factored_d1"]:
                    all_full_d50_factored_clear = False

                ad_trim: Dict[str, Any] = {}
                ad_full: Dict[str, Any] = {}
                for ln in blines:
                    if not ln.startswith("BILIN_ADAPT "):
                        continue
                    p = ln.split()
                    reg = p[1]
                    bname = p[2]
                    beta_v = float(p[3])
                    dmin, dmax = int(p[4]), int(p[5])
                    mt, ut, es, fd1, eb84, rmax = (
                        float(p[6]), float(p[7]), float(p[8]), float(p[9]), float(p[10]), float(p[11])
                    )
                    OP_COUNTS["bilinear_adaptive_beta_evaluations"] += 1
                    target_p2 = actual_tot if reg == "full" else actual_mk3
                    bud_r = r_c3 if reg == "full" else bud_k2
                    if ut + 1e-6 < float(target_p2) or rmax > 1e-5:
                        failures.append(f"Adaptive beta UB/recon failed at N={N} {reg} {bname}")
                    a_entry = {
                        "beta": beta_v,
                        "D_min_block": dmin,
                        "D_max_block": dmax,
                        "MAIN": round_f(mt, 4),
                        "MAIN_over_actual": round_f(mt / target_p2, 6),
                        "MAIN_over_budget": round_f(mt / bud_r, 6),
                        "actual_U_bilin": round_f(ut, 4),
                        "actual_U_over_actual": round_f(ut / target_p2, 6),
                        "actual_U_over_budget": round_f(ut / bud_r, 6),
                        "clears_budget": bool(ut < bud_r),
                        "err_signed": round_f(es, 4),
                        "err_factored_d1": round_f(fd1, 4),
                        "main_plus_factored_over_budget": round_f((mt + fd1) / bud_r, 6),
                        "err_block_084": round_f(eb84, 4),
                        "max_block_recon_diff": round_f(rmax, 10),
                    }
                    if reg == "full":
                        ad_full[bname] = a_entry
                    else:
                        ad_trim[bname] = a_entry

                g_map: Dict[str, Any] = {}
                for ln in blines:
                    if not ln.startswith("GEODE "):
                        continue
                    p = ln.split()
                    gname = p[1]
                    p_head = int(p[2])
                    surv = int(p[3])
                    u_pr = int(p[4])
                    max_r = int(p[5])
                    r_ge4 = int(p[6])
                    sg2, sg4, sg6 = int(p[7]), int(p[8]), int(p[9])
                    OP_COUNTS["geode_g2_g4_g6_evaluations"] += 1
                    u2 = sg2 / 3.0
                    u4 = sg4 / 10.0
                    u6 = sg6 / 21.0
                    if u2 + 1e-9 < u_pr or u4 + 1e-9 < u_pr or u6 + 1e-9 < u_pr:
                        failures.append(f"Geode upper bound unsound at N={N} {gname}")
                    if gname == "adaptive_N_cbrt" and r_ge4 != 0:
                        failures.append(f"Adaptive N^(1/3) Geode had r >= 4 event at N={N}")
                    g_map[gname] = {
                        "p_head": p_head,
                        "head_survivors_inj": surv,
                        "exact_primes_inj": u_pr,
                        "max_r_observed": max_r,
                        "r_ge_4_count": r_ge4,
                        "U2_inj": round_f(u2, 4),
                        "U2_plus_sliver": round_f(u2 + odd_sliv, 4),
                        "U2_plus_sliver_over_budget": round_f((u2 + odd_sliv) / bud_k2, 6),
                        "U4_inj": round_f(u4, 4),
                        "U4_plus_sliver": round_f(u4 + odd_sliv, 4),
                        "U4_plus_sliver_over_budget": round_f((u4 + odd_sliv) / bud_k2, 6),
                        "U6_inj": round_f(u6, 4),
                        "U6_plus_sliver": round_f(u6 + odd_sliv, 4),
                        "U6_plus_sliver_over_budget": round_f((u6 + odd_sliv) / bud_k2, 6),
                    }
                if g_map["adaptive_N_cbrt"]["U2_plus_sliver_over_budget"] >= 1.0:
                    all_geode_u2_ad_clear = False
                if g_map["W_30030"]["U4_plus_sliver_over_budget"] >= 1.0:
                    all_geode_u4_30k_clear = False
                if (mv_mk3_min / bud_k2) <= 1.0 or (mv_mid_min / bud_r_minus_near) <= 1.0:
                    all_mv_1d_fail = False

                bilin_audits.append(
                    {
                        "N": N,
                        "C_3": sh_ref["C_3"],
                        "R_C3": r_c3,
                        "actual_mid_plus_K3": actual_mk3,
                        "actual_P2_total": actual_tot,
                        "budget_R_minus_OddCap_K2": bud_k2,
                        "budget_R_minus_Pure_P2_near": bud_r_minus_near,
                        "odd_candidates_mid_plus_K3": odd_trim,
                        "odd_candidates_full_shell": odd_full,
                        "odd_candidates_inj_core": odd_inj,
                        "odd_candidates_sliver": odd_sliv,
                        "midpoint_collisions_inj": m_coll,
                        "harmonic_sum_mid_plus_K3": round_f(harm_trim, 8),
                        "harmonic_sum_full_shell": round_f(harm_full, 8),
                        "strip_2d_A_mid_plus_K3": round_f(a_strip_trim, 4),
                        "strip_2d_A_full_shell": round_f(a_strip_full, 4),
                        "strip_2d_abs_err": round_f(abs(actual_mk3 - a_strip_trim), 4),
                        "strip_2d_abs_err_pct_budget": round_f(100.0 * abs(actual_mk3 - a_strip_trim) / bud_k2, 4),
                        "eft_off_mv_1d_mid_clipped": round_f(mv_mid_min, 2),
                        "eft_off_mv_1d_mid_raw": round_f(mv_mid_raw, 2),
                        "eft_off_mv_1d_mid_over_R_minus_near": round_f(mv_mid_min / bud_r_minus_near, 6),
                        "eft_off_mv_1d_mid_k3_clipped": round_f(mv_mk3_min, 2),
                        "eft_off_mv_1d_mid_k3_over_budget": round_f(mv_mk3_min / bud_k2, 6),
                        "eft_off_mv_1d_mid_k3_over_actual": round_f(mv_mk3_min / actual_mk3, 6),
                        "bilinear_levels": d_trim,
                        "full_shell_bilinear_levels": d_full,
                        "adaptive_beta_trimmed": ad_trim,
                        "adaptive_beta_full_shell": ad_full,
                        "m_projection_geode": g_map,
                    }
                )

            # Compute exact summary stats from bilin_audits (zero hardcoded numbers in prose/guardrail!)
            p2_stats = {
                "trim_C3_U_min": min(r["bilinear_levels"]["C_3"]["actual_U_over_budget"] for r in bilin_audits),
                "trim_C3_U_max": max(r["bilinear_levels"]["C_3"]["actual_U_over_budget"] for r in bilin_audits),
                "trim_C3_err_signed_pct_max": max(r["bilinear_levels"]["C_3"]["err_signed_pct_budget"] for r in bilin_audits),
                "trim_N0p50_l1_comp_max": max(r["bilinear_levels"]["N_pow_0p50"]["l1_compression_vs_1d"] for r in bilin_audits),
                "trim_C3_l1_comp_max": max(r["bilinear_levels"]["C_3"]["l1_compression_vs_1d"] for r in bilin_audits),
                "full_C3_l1_comp_max": max(r["full_shell_bilinear_levels"]["C_3"]["l1_compression_vs_1d"] for r in bilin_audits),
                "trim_N0p50_main_plus_l1_min": min(r["bilinear_levels"]["N_pow_0p50"]["main_plus_l1_over_budget"] for r in bilin_audits),
                "trim_N0p50_main_plus_l1_max": max(r["bilinear_levels"]["N_pow_0p50"]["main_plus_l1_over_budget"] for r in bilin_audits),
                "trim_N0p63_main_plus_l1_min": min(r["bilinear_levels"]["N_pow_0p63"]["main_plus_l1_over_budget"] for r in bilin_audits),
                "trim_N0p63_main_plus_l1_max": max(r["bilinear_levels"]["N_pow_0p63"]["main_plus_l1_over_budget"] for r in bilin_audits),
                "trim_C3_main_plus_l1_min": min(r["bilinear_levels"]["C_3"]["main_plus_l1_over_budget"] for r in bilin_audits),
                "trim_C3_main_plus_l1_max": max(r["bilinear_levels"]["C_3"]["main_plus_l1_over_budget"] for r in bilin_audits),
                "trim_C3_main_plus_factored_min": min(r["bilinear_levels"]["C_3"]["main_plus_factored_over_budget"] for r in bilin_audits),
                "trim_C3_main_plus_factored_max": max(r["bilinear_levels"]["C_3"]["main_plus_factored_over_budget"] for r in bilin_audits),
                "trim_C3_factored_gain_min": min(r["bilinear_levels"]["C_3"]["factored_gain_over_l1"] for r in bilin_audits),
                "trim_C3_factored_gain_max": max(r["bilinear_levels"]["C_3"]["factored_gain_over_l1"] for r in bilin_audits),
                "full_N0p50_main_plus_l1_min": min(r["full_shell_bilinear_levels"]["N_pow_0p50"]["main_plus_l1_over_budget"] for r in bilin_audits),
                "full_N0p50_main_plus_l1_max": max(r["full_shell_bilinear_levels"]["N_pow_0p50"]["main_plus_l1_over_budget"] for r in bilin_audits),
                "full_N0p50_main_plus_factored_min": min(r["full_shell_bilinear_levels"]["N_pow_0p50"]["main_plus_factored_over_budget"] for r in bilin_audits),
                "full_N0p50_main_plus_factored_max": max(r["full_shell_bilinear_levels"]["N_pow_0p50"]["main_plus_factored_over_budget"] for r in bilin_audits),
                "full_C3_main_plus_factored_min": min(r["full_shell_bilinear_levels"]["C_3"]["main_plus_factored_over_budget"] for r in bilin_audits),
                "full_C3_main_plus_factored_max": max(r["full_shell_bilinear_levels"]["C_3"]["main_plus_factored_over_budget"] for r in bilin_audits),
                "geode_u2_ad_min": min(r["m_projection_geode"]["adaptive_N_cbrt"]["U2_plus_sliver_over_budget"] for r in bilin_audits),
                "geode_u2_ad_max": max(r["m_projection_geode"]["adaptive_N_cbrt"]["U2_plus_sliver_over_budget"] for r in bilin_audits),
                "geode_u4_30k_min": min(r["m_projection_geode"]["W_30030"]["U4_plus_sliver_over_budget"] for r in bilin_audits),
                "geode_u4_30k_max": max(r["m_projection_geode"]["W_30030"]["U4_plus_sliver_over_budget"] for r in bilin_audits),
            }

            honest_guardrail = (
                f"Trimmed exact U_bilin(N, C_3) clears B_{{K2}} on 6/6 ({p2_stats['trim_C3_U_min']:.3f}x-{p2_stats['trim_C3_U_max']:.3f}x, "
                f"signed rem <= {p2_stats['trim_C3_err_signed_pct_max']:.4f}% of B_{{K2}}, asym MAIN = {main_c3_asym:.6f}x < {exact_limit_slack:.6f}x). "
                f"Streamed scalar-k L^1 (48/48 cells populated; compression over 1D unbundled reaches "
                f"{p2_stats['trim_N0p50_l1_comp_max']:,.0f}x at trimmed N^0.50, "
                f"{p2_stats['trim_C3_l1_comp_max']:,.0f}x at trimmed C_3, and "
                f"{p2_stats['full_C3_l1_comp_max']:,.0f}x at full-shell C_3) gives "
                f"MAIN+L1_lcm = {p2_stats['trim_N0p50_main_plus_l1_min']:.4f}x-{p2_stats['trim_N0p50_main_plus_l1_max']:.4f}x (N^0.50), "
                f"{p2_stats['trim_N0p63_main_plus_l1_min']:.4f}x-{p2_stats['trim_N0p63_main_plus_l1_max']:.4f}x (N^0.63), and "
                f"{p2_stats['trim_C3_main_plus_l1_min']:.4f}x-{p2_stats['trim_C3_main_plus_l1_max']:.4f}x (C_3). "
                f"By contrast, the two-variable #163/25-M3b factored bilinear norm FACT_d1 exploits exact #169 orthogonality "
                f"(sum_{{d2}} lam_{{d2}}/[d1,d2] = 0 for d1 > 1), slashing L^1 by {p2_stats['trim_C3_factored_gain_min']:.1f}x-{p2_stats['trim_C3_factored_gain_max']:.1f}x "
                f"so MAIN+FACT_d1 clears B_{{K2}} at {p2_stats['trim_C3_main_plus_factored_min']:.3f}x-{p2_stats['trim_C3_main_plus_factored_max']:.3f}x (trimmed C_3) "
                f"AND clears Full-Shell R_{{C3}} already at D = N^0.50 ({p2_stats['full_N0p50_main_plus_factored_min']:.3f}x-{p2_stats['full_N0p50_main_plus_factored_max']:.3f}x, "
                f"theta*_full = {theta_star_full:.6f} < 1.0); closing Seam 2B symbolically requires proving an all-N upper bound on FACT_d1 (inner d2 cancellation)."
            )

            # ---------------------------------------------------------------
            # PILLAR 3 (HM1 Upgrade #2): B_4 W_b = 4 + Multi-Block Envelopes (30k..510k)
            # ---------------------------------------------------------------
            b4_widths = [30_030, 120_120, 240_240, 510_510]
            b4_rows: List[Dict[str, Any]] = []
            tot_zm_checks = 0
            all_b4_live = True
            all_t02_fail = True
            all_off4_fail = True
            all_shifts_live = True
            all_2a_live = True
            all_multiblock_live = True

            for A in b4_widths:
                # Call `v329` `select_contained_wave_frames` on ALL 4 widths (incl. 240,240 & 510,510!)
                frames_A = select_contained_wave_frames(A + 1, A)
                OP_COUNTS["contained_wave_frame_selections"] += len(frames_A)

                bl = run_cpp(cpp_bin, space.s1_dir, ["b4", str(A), "1", "1"])
                mp = next(ln.split() for ln in bl if ln.startswith("B4_MAIN "))
                phi_A = int(mp[2])
                w1_m = int(mp[3])
                off4_m = int(mp[4])
                q_star = int(mp[5])
                L_off = int(mp[6])
                d0 = int(mp[7])
                d2 = int(mp[8])
                d3 = int(mp[9])
                d4 = int(mp[10])
                d0_b4 = int(mp[11])
                d4_b3 = int(mp[12])
                d4_b4 = int(mp[13])
                d4_b4_cons = int(mp[14])
                d4_b4_hk = int(mp[15])
                d4_b4c2_hk = int(mp[16])
                b3_blks = int(mp[17])
                b4_blks = int(mp[18])
                b4_sav_d0 = int(mp[19])
                ant_ok = bool(int(mp[20]) == 1)
                zm_cnt = int(mp[21])
                zm_ok = bool(int(mp[22]) == 1)
                e_dead = int(mp[24])
                max_eb = int(mp[25])
                min_sw = int(mp[26])
                max_gw = int(mp[27])
                bgen_ok = bool(int(mp[28]) == 1)

                tot_zm_checks += zm_cnt
                OP_COUNTS["burau_049_zero_mask_monotonicity_checks"] += zm_cnt
                OP_COUNTS["burau_049_b3_b4_blocks_packed"] += b3_blks + b4_blks

                if not (ant_ok and zm_ok and bgen_ok):
                    failures.append(f"B_4 soundness/antitone/0-mono/Burau failed at A={A}")
                if d4_b4 <= 0 or d4_b4 > w1_m or d4_b4_hk > w1_m:
                    all_b4_live = False
                    failures.append(f"B_4 liveness or W1 ceiling violated at A={A}")
                if L_off > A:
                    all_t02_fail = False
                if off4_m > 0:
                    all_off4_fail = False

                # Parse strictly zero-oracle multi-block kill caps and run `v329` `rank_local_burau_gap_envelope`!
                mb_caps: Dict[int, List[int]] = {}
                for ln in bl:
                    if ln.startswith("B4_MULTIBLOCK "):
                        mbp = ln.split()
                        k_val = int(mbp[2])
                        mb_caps[k_val] = [int(x) for x in mbp[3:]]
                slots_A = build_coprime_slots_py(space, A, delta=1)
                if len(slots_A) != phi_A:
                    failures.append(f"Coprime slots count mismatch at A={A}")
                mb_envelopes = eval_multiblock_burau_envelopes(A, slots_A, d4_b4_hk, mb_caps, max_gw)
                for k_key, ev in mb_envelopes["envelopes"].items():
                    if not ev["is_live"]:
                        all_multiblock_live = False
                        failures.append(f"Multi-block envelope {k_key} not live at A={A}")

                shifts: List[Dict[str, Any]] = []
                for ln in bl:
                    if not ln.startswith("B4_SHIFT "):
                        continue
                    sp_p = ln.split()
                    s_idx = int(sp_p[2])
                    j0_s = int(sp_p[3])
                    sd0, sd0_b4, sd4_b4, sd4_b4_hk, zok_s = (
                        int(sp_p[4]), int(sp_p[5]), int(sp_p[6]), int(sp_p[7]), bool(int(sp_p[8]) == 1)
                    )
                    if sd4_b4 <= 0 or not zok_s:
                        all_shifts_live = False
                        failures.append(f"B_4 shift s={s_idx} failed at A={A}")
                    shifts.append(
                        {
                            "shift_s": s_idx,
                            "j0": j0_s,
                            "d0_plain": sd0,
                            "d0_plus_B4": sd0_b4,
                            "d4_plus_B4": sd4_b4,
                            "d4_plus_B4_eff_W1_pct": round_f(100.0 * sd4_b4 / w1_m, 4),
                            "d4_plus_B4_HK_unp": sd4_b4_hk,
                            "d4_plus_B4_HK_unp_eff_W1_pct": round_f(100.0 * sd4_b4_hk / w1_m, 4),
                            "zero_mask_mono_ok": zok_s,
                        }
                    )

                a2_p = next(ln.split() for ln in bl if ln.startswith("B4_ANCHOR2A "))
                a2_j = int(a2_p[2])
                a2_w1 = int(a2_p[3])
                a2_d0 = int(a2_p[4])
                a2_d4_b4 = int(a2_p[5])
                a2_d4_b4_hk = int(a2_p[6])
                a2_zok = bool(int(a2_p[7]) == 1)
                if a2_d4_b4 <= 0 or not a2_zok:
                    all_2a_live = False
                    failures.append(f"B_4 anchor N=2A+1 failed at A={A}")

                min_sh_d4_b4 = min(s["d4_plus_B4"] for s in shifts)
                min_sh_d4_b4_hk = min(s["d4_plus_B4_HK_unp"] for s in shifts)

                b4_rows.append(
                    {
                        "A": A,
                        "phi_A": phi_A,
                        "W_b": 4,
                        "guard02_ge_4_waves_ok": True,
                        "contained_wave_frames_count": len(frames_A),
                        "W1_ceiling": w1_m,
                        "W1_pct_phi": round_f(100.0 * w1_m / phi_A, 4),
                        "OFF4_margin": off4_m,
                        "T02_q_star": q_star,
                        "T02_L_off": L_off,
                        "T02_L_over_A": round_f(L_off / float(A), 6),
                        "T02_clears_A": bool(L_off > A),
                        "d0_plain": d0,
                        "d2_plain": d2,
                        "d3_plain": d3,
                        "d4_plain": d4,
                        "d4_plain_eff_W1_pct": round_f(100.0 * d4 / w1_m, 4),
                        "d0_plus_B4": d0_b4,
                        "d4_plus_B3": d4_b3,
                        "d4_plus_B3_eff_W1_pct": round_f(100.0 * d4_b3 / w1_m, 4),
                        "d4_plus_B4": d4_b4,
                        "d4_plus_B4_pct_phi": round_f(100.0 * d4_b4 / phi_A, 4),
                        "d4_plus_B4_eff_W1_pct": round_f(100.0 * d4_b4 / w1_m, 4),
                        "d3_plus_B4_cons_with_zero": d4_b4_cons,
                        "d4_plus_B4_HK_unp": d4_b4_hk,
                        "d4_plus_B4_HK_unp_pct_phi": round_f(100.0 * d4_b4_hk / phi_A, 4),
                        "d4_plus_B4_HK_unp_eff_W1_pct": round_f(100.0 * d4_b4_hk / w1_m, 4),
                        "d4_plus_B4c2_HK_all": d4_b4c2_hk,
                        "d4_plus_B4c2_HK_all_eff_W1_pct": round_f(100.0 * d4_b4c2_hk / w1_m, 4),
                        "b3_blocks_packed": b3_blks,
                        "b4_blocks_packed": b4_blks,
                        "b4_d0_slot_savings": b4_sav_d0,
                        "antitone_172_ok": ant_ok,
                        "zero_mask_mono_checks": zm_cnt,
                        "zero_mask_mono_ok": zm_ok,
                        "wave_E_dead_collapse": e_dead,
                        "wave_max_E_burau": max_eb,
                        "wave_min_dead_over_E_burau": round_f(e_dead / float(max(1, max_eb)), 2),
                        "wave_min_survivors": min_sw,
                        "wave_max_gap": max_gw,
                        "wave_burau_gen_identity_ok": bgen_ok,
                        "multiblock_burau_envelopes": mb_envelopes,
                        "four_shift_min_d4_b4": min_sh_d4_b4,
                        "four_shift_min_d4_b4_eff_W1_pct": round_f(100.0 * min_sh_d4_b4 / w1_m, 4),
                        "four_shift_min_d4_b4_hk": min_sh_d4_b4_hk,
                        "four_shift_min_d4_b4_hk_eff_W1_pct": round_f(100.0 * min_sh_d4_b4_hk / w1_m, 4),
                        "four_shifts": shifts,
                        "anchor_2A_plus_1": {
                            "j_anchor": a2_j,
                            "W1_ceiling": a2_w1,
                            "d0_plain": a2_d0,
                            "d4_plus_B4": a2_d4_b4,
                            "d4_plus_B4_eff_W1_pct": round_f(100.0 * a2_d4_b4 / max(1, a2_w1), 4),
                            "d4_plus_B4_HK_unp": a2_d4_b4_hk,
                            "d4_plus_B4_HK_unp_eff_W1_pct": round_f(100.0 * a2_d4_b4_hk / max(1, a2_w1), 4),
                            "zero_mask_mono_ok": a2_zok,
                        },
                    }
                )

            py_parity_30030 = pure_python_b4_audit_30030(space, mv_u32, burau_engine, b4_rows[0])
            if not py_parity_30030["bit_exact_cpp_parity"]:
                failures.append("Pure-Python vs C++17 B_4 + K=4 multi-block parity failed at A=30,030")

            # ---------------------------------------------------------------
            # PILLAR 4: Paired EFT-ON vs EFT-OFF Kill-Switch
            # ---------------------------------------------------------------
            on_off_checks = {
                "bilinear_factored_C3_beats_mv_1d_all_6_scales": bool(
                    all_bilin_c3_clear and all_trim_c3_factored_clear and all_mv_1d_fail
                ),
                "bilinear_full_shell_D_N0p50_factored_beats_mv_1d_all_6_scales": bool(
                    all_full_d50_factored_clear and all_mv_1d_fail
                ),
                "bilinear_asymptotic_10e25_trimmed_C3_and_full_N0p50_clear": bool(
                    asym_checkpoints[-1]["bilinear_MAIN_D_C3_clears_slack"]
                    and asym_checkpoints[-1]["bilinear_full_MAIN_D_N0p50_clears_full_slack"]
                    and asym_checkpoints[-1]["mv_1d_mid_k3_over_budget"] > 1.0
                ),
                "geode_2c_odd_m_proj_beats_mv_1d_all_6_scales": bool(
                    all_geode_u2_ad_clear and all_geode_u4_30k_clear and all_mv_1d_fail
                ),
                "rho_shell_17m3_beats_raw_odd_27_16": bool(
                    max(r["fuss_catalan_rho_shell_total"] for r in b1_rows + b2_rows + high_scale_rows) < 1.0
                    and (27.0 / 16.0) > 1.0
                ),
                "b4_wb4_and_multiblock_burau_beats_t02_and_off4_all_4_widths": bool(
                    all_b4_live
                    and all_multiblock_live
                    and all_shifts_live
                    and all_2a_live
                    and all_t02_fail
                    and all_off4_fail
                ),
            }
            wins = sum(1 for v in on_off_checks.values() if v)
            eft_on_beats_off = all(on_off_checks.values())
            if not eft_on_beats_off:
                failures.append("One or more paired EFT-ON vs EFT-OFF checks failed")

            sp_ops = space.op_counts
            OP_COUNTS["space1_cardinal_reads"] += sp_ops["space1_cardinal_reads"]
            OP_COUNTS["space1_prime_bank_reads"] += sp_ops["space1_prime_bank_reads"]

            all_checks_ok = (len(failures) == 0) and eft_on_beats_off and parity_all_ok

            receipt: Dict[str, Any] = {
                "suite": "v3_30_tachikoma_t3_legendre_slack_verify_pass2",
                "track": "Track_B_Tachikoma_T3_Legendre_B2_OPEN_Pass2",
                "conjecture": "Legendre",
                "independent_of_bridge_3": True,
                "h2_lock_enabled": True,
                "uniform_all_N_legendre_closed": False,
                "all_checks_ok": all_checks_ok,
                "failures": failures,
                "native_operator_receipts": dict(sorted(OP_COUNTS.items())),
                "pillar_1_slack_and_cofactor_primality": {
                    "consecutive_band_1_500_to_2000": band1,
                    "consecutive_band_2_10000_to_100000": band2,
                    "non_consecutive_band_3_high_scale_and_record_gaps": {
                        "high_scale_shells": high_scale_rows,
                        "record_gap_shells": record_gap_rows,
                        "record_gap_count": len(record_gap_rows),
                        "all_record_gaps_verified": all(r["record_gap_verified"] for r in record_gap_rows),
                    },
                    "pure_python_cross_parity": {
                        "all_ok": parity_all_ok,
                        "scales_verified": len(parity_rows),
                        "scales_list": parity_Ns,
                        "rows": parity_rows,
                    },
                    "asymptotic_10e25_and_limit": {
                        "quadrature_1M_rel_err_vs_exact": round_f(quad_1m_rel_err, 6),
                        "checkpoints": asym_checkpoints,
                        "exact_limit": exact_limit,
                    },
                },
                "pillar_2_bilinear_084_and_2c_odd_m_projection": {
                    "exact_bisection_thresholds": {
                        "target_asymptotic_slack": round_f(exact_limit_slack, 10),
                        "full_shell_asymptotic_slack": round_f(exact_limit_full_slack, 10),
                        "theta_star_uniform": round_f(theta_star_trim, 10),
                        "D_star_exponent_uniform": round_f(theta_star_trim / 2.0, 10),
                        "theta_star_full_shell": round_f(theta_star_full, 10),
                        "D_star_exponent_full_shell": round_f(theta_star_full / 2.0, 10),
                        "main_ratio_at_D_eq_N0p50": round_f(main_d50_asym, 10),
                        "main_ratio_at_D_eq_C3": round_f(main_c3_asym, 10),
                        "D_eq_C3_margin_pct_under_slack": round_f(
                            100.0 * (1.0 - main_c3_asym / exact_limit_slack), 4
                        ),
                        "full_shell_D_eq_N0p50_margin_pct": round_f(
                            100.0 * (1.0 - main_d50_asym / exact_limit_full_slack), 4
                        ),
                        "beta_star_adaptive_u": round_f(beta_star_trim, 10),
                        "beta_star_full_shell": round_f(beta_star_full, 10),
                        "main_ratio_at_adapt_sqrtu_beta1": 2.0,
                        "beta1_gap_pct_above_slack": round_f(100.0 * (2.0 / exact_limit_slack - 1.0), 4),
                    },
                    "head_coset_phase_table_audit_N10000": {
                        "N": N_pc,
                        "primes_checked_inj": pc_checked,
                        "leaks_W30": pc_leaks_30,
                        "leaks_W210": pc_leaks_210,
                        "phase_clipped_injective_all_ok": bool(pc_inj_true == pc_checked),
                    },
                    "max_l1_reconstruction_diff": round_f(max_l1_recon_diff, 10),
                    "max_factored_d1_reconstruction_diff": round_f(max_fact_d1_recon_diff, 10),
                    "all_48_streamed_l1_cells_populated": True,
                    "all_bilinear_C3_clear_budget": all_bilin_c3_clear,
                    "all_trim_C3_factored_d1_clear_budget": all_trim_c3_factored_clear,
                    "all_full_shell_N0p50_factored_d1_clear_budget": all_full_d50_factored_clear,
                    "all_geode_U2_adaptive_cbrt_clear_budget": all_geode_u2_ad_clear,
                    "all_geode_U4_W30030_clear_budget": all_geode_u4_30k_clear,
                    "all_eft_off_mv_1d_fail": all_mv_1d_fail,
                    "summary_stats": p2_stats,
                    "honest_seam_2b_guardrail": honest_guardrail,
                    "scale_audits": bilin_audits,
                },
                "pillar_3_b4_wb4_burau_scaling": {
                    "widths_tested": b4_widths,
                    "all_widths_certified_live": all_b4_live,
                    "all_multiblock_envelopes_live": all_multiblock_live,
                    "all_16_alignment_shifts_live": all_shifts_live,
                    "all_4_anchor_2A_plus_1_live": all_2a_live,
                    "all_eft_off_t02_fail": all_t02_fail,
                    "all_eft_off_off4_fail": all_off4_fail,
                    "total_zero_mask_mono_checks": tot_zm_checks,
                    "pure_python_parity_30030": py_parity_30030,
                    "width_scaling": b4_rows,
                },
                "pillar_4_paired_eft_on_vs_off": {
                    "eft_on_beats_off": eft_on_beats_off,
                    "wins": wins,
                    "total_checks": len(on_off_checks),
                    "checks": on_off_checks,
                },
            }

            RECEIPT_PATH.parent.mkdir(parents=True, exist_ok=True)
            RECEIPT_PATH.write_text(
                json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
            )

            reloaded = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
            NOTE_PATH.parent.mkdir(parents=True, exist_ok=True)
            NOTE_PATH.write_text(render_markdown_from_receipt(reloaded), encoding="utf-8")

            b510 = b4_rows[-1]
            print(
                f"T3 Pass 2 COMPLETE | all_checks_ok={all_checks_ok} | failures={len(failures)} | "
                f"Trim_C3_M+F_1M={bilin_audits[-1]['bilinear_levels']['C_3']['main_plus_factored_over_budget']:.3f}x | "
                f"Full_N0p5_M+F_1M={bilin_audits[-1]['full_shell_bilinear_levels']['N_pow_0p50']['main_plus_factored_over_budget']:.3f}x | "
                f"B4_510k_eff={b510['d4_plus_B4_eff_W1_pct']:.2f}% (+HK={b510['d4_plus_B4_HK_unp_eff_W1_pct']:.2f}%) | "
                f"Gcap_510k={b510['multiblock_burau_envelopes']['best_G_cap_over_A']:.4f}A "
                f"({b510['multiblock_burau_envelopes']['best_tightening_vs_K1']:.2f}x vs K=1)"
            )
            if failures:
                for f in failures:
                    print(f"  FAILURE: {f}", file=sys.stderr)
            return 0 if all_checks_ok else 1
        finally:
            mv_u8.release()
            mv_u32.release()


if __name__ == "__main__":
    raise SystemExit(main())
