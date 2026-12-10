#!/usr/bin/env python3
"""Track B Multi-Bias Verification Tachikoma T2 — Pass 2 (`v3.29-research`).

Independent Goldbach `GB-SEAM-KAPPA` verification engine on `A.7` Extremis `[7, p_0^2)`:
- Engine A: Direct read-only Space #1 (`EFTSpace`) exact integer verification (`E <= 10M`).
- Engine B: External C++17 zero-sieve `#171` prime-bank multiplicative-inverse division
  kernel compiled strictly in `/tmp/v329_t2_gb` (`OMP_NUM_THREADS=4`, zero sieves, zero
  flat owner tables, zero binaries in `.git`), bit-exact cross-checked against Space #1
  on all targets `E <= 10M` and extended through `100M`.

Pass 1 Core + HM1 Pass-2 Upgrades (`T2-P2-1` & `T2-P2-2`):
1. `T2-P2-1` — Independent Exact-`Q` Verification & Adversarial `gpf_dbl_ext >= 1` Stress-Test
   of `#169` Extremis Zero-Mean Gram & Weighted-Gram Cauchy-Schwarz Receiver:
   - Across all `15` Pass-1 point targets PLUS `2` explicit twin-prime adversarial
     `gpf_dbl_ext >= 1` targets (`E = 3119*3121 + 6247 = 9,740,646` inside Space #1, and
     `E = 9929*9931 + 19889 = 98,624,788` at `100M`):
     (a) Exact `#169` identity `G_{0,0}(S_c_ext, E, q) = -q*|S_c_ext|*d_R_ext(q) - q*1_{q in S_c_ext}`
         (for all `q |/- E`) and diagonal identity `G_{0,0} = |S_c_ext| + q*(q-2)*1_{q in S_c_ext}`
         (for `q | E`), plus exact conservation `U_cd_ext + gpf_dbl_ext == sum N_R_ext(q)`;
     (b) Pure-`Q` square-root-free Cauchy-Schwarz Lean certificate (`LAW-4` zero-R/C):
         `H_late + U_cd_{q|E}_ext / |S_c_ext| < 1` AND
         `H_late * E_{169,w}(E) < (1 - H_late - U_cd_{q|E}_ext / |S_c_ext|)^2` (`E_{169,w} < 0.87177`);
     (c) Paired `EFT-OFF` `#169` kill-switch: unscreened `[5, sqrt(E)]` weighted-Gram energy &
         classical Large-Sieve cap `(p_0^2 + E) / |S_c_ext|` (`0%` pass) vs. `EFT-ON` (`100%` pass).
2. `T2-P2-2` — Telescope & Rail-Reference Reconciliation + `K = 385` `L^2 -> L^inf` Variance Audit:
   - Late-divisor fix `nu_ext[p] = nb if p <= C3 else (0 if E % p == 0 else 1)`.
   - Independent exact-`Q` verification of all `3` upper-arm Extremis telescopes starting from
     `P_low_ext` / `S_c_ext`: standard `nu/p`, Prime-Conditioned `1/(p - 1)` (`D_cond/A_cond -> 0.109464`),
     and `post_c3_tail` (`D_tail/A_tail -> 0.114077`), plus exact Lambert-`W(1)/(1 + W(1)) ~= 0.361896`
     `cube`/`mid_lo` (`< 0`) vs. `mid_hi`/`z2` (`> 0`) sign split across all `17` point targets.
   - Active-Mod-6-rail `R_U_ext^{rail}` reported alongside unconditioned `R_U_ext` across all
     point targets and `10M` 6-rail / `100M` chains, plus exact `Var_K` & `sqrt(K * Var_K)`
     (`L^2 -> L^inf`) in `summarize_chain_horizons`.

Strict `NFF-LAW-2c` hygiene: zero `.lean` edits, zero CSVs, zero `math.gcd`, zero 3-arg
`pow`, zero Eratosthenes sieves / flat lookup tables, zero wall-clock timestamps.
"""
from __future__ import annotations

import json
import math
import os
import struct
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
PYTHON_ROOT = REPO_ROOT / "Python"
if str(PYTHON_ROOT) not in sys.path:
    sys.path.insert(0, str(PYTHON_ROOT))

from eft_kernel_lib.engines.v328_receiver_primitives import (
    clamped_rho_eff_box_margin,
    extremis_sliver_spec,
    goldbach_three_mur_rail_class,
    icbrt_exact,
    next_prime_from_bank,
    signed_omc_telescope_split,
)
from eft_kernel_lib.ref.space_access import (
    EFTSpace,
    lifted_quotient_shear,
    omc_defect,
    qr_complement_borrow,
    reciprocal_quotient_rail,
    wave_shear_quotient_witness,
)
from eft_kernel_lib.ref.spec_contracts import exact_common_divisor, isqrt_exact

LAB_DIR = REPO_ROOT / "research" / "v3_29_FourReceiver_SymbolicAssault_Lab" / "multibias_shards"
RECEIPT_PATH = LAB_DIR / "receipt_t2_goldbach_extremis_verify.json"
TMP_BUILD_DIR = Path("/tmp/v329_t2_gb")

# Exact Lambert W(1) satisfying W(1) * exp(W(1)) = 1, and alpha_tel* = W(1) / (1 + W(1))
LAMBERT_W1 = 0.567143290409783873
ALPHA_TEL_STAR = LAMBERT_W1 / (1.0 + LAMBERT_W1)  # 0.3618962566348892
EULER_MASCHERONI = 0.577215664901532861
COND_TELESCOPE_ASYMP_LIMIT = 1.0 - math.exp(EULER_MASCHERONI) / 2.0  # 0.109464
TAIL_TELESCOPE_ASYMP_LIMIT = 1.0 - 3.0 / (2.0 * (1.0 + math.log(2.0)))  # 0.114077
ASYMP_E169_CRIT = ((1.0 - math.log(1.5)) ** 2) / math.log(1.5)  # 0.871771

# ---------------------------------------------------------------------------
# External C++17 Zero-Sieve `#171` Prime-Bank Division Helper (Strictly in /tmp)
# ---------------------------------------------------------------------------

CPP_KERNEL_SOURCE = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

struct PrimeBankDiv {
    uint32_t p;
    uint32_t inv_p;
    uint32_t lim_p;
    uint64_t p_sq;
};

static uint32_t odd_inv_mod_2_32(uint32_t p) {
    // 5-step Hensel lift for odd p: p * inv == 1 (mod 2^32)
    uint32_t inv = 1u;
    for (int i = 0; i < 5; ++i) {
        inv *= (2u - p * inv);
    }
    return inv;
}

static inline bool admissible_mod6(uint32_t y, uint32_t e_mod6) {
    const uint32_t r = y % 6u;
    if (e_mod6 == 0u) return (r == 1u || r == 5u);
    if (e_mod6 == 2u) return (r == 1u);
    return (r == 5u);
}

static std::vector<PrimeBankDiv> load_prime_bank(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) {
        std::cerr << "Failed to open prime bank: " << path << "\n";
        std::exit(2);
    }
    uint32_t count = 0;
    in.read(reinterpret_cast<char*>(&count), sizeof(count));
    std::vector<uint32_t> raw(count);
    in.read(reinterpret_cast<char*>(raw.data()), sizeof(uint32_t) * count);
    std::vector<PrimeBankDiv> bank;
    bank.reserve(count);
    for (uint32_t p : raw) {
        if (p < 3u) continue;
        PrimeBankDiv d;
        d.p = p;
        d.inv_p = odd_inv_mod_2_32(p);
        d.lim_p = 0xFFFFFFFFu / p;
        d.p_sq = static_cast<uint64_t>(p) * static_cast<uint64_t>(p);
        bank.push_back(d);
    }
    return bank;
}

static inline uint32_t min_owner_odd_bank(
    uint32_t n,
    const PrimeBankDiv* bank,
    size_t bank_len
) {
    for (size_t i = 0; i < bank_len; ++i) {
        if (bank[i].p_sq > static_cast<uint64_t>(n)) break;
        if (static_cast<uint32_t>(n * bank[i].inv_p) <= bank[i].lim_p) {
            return bank[i].p;
        }
    }
    return n;
}

static inline uint32_t proper_head_owner_odd(
    uint32_t n,
    const PrimeBankDiv* bank,
    size_t head_len
) {
    for (size_t i = 0; i < head_len; ++i) {
        const uint32_t p = bank[i].p;
        if (p >= n) break;
        if (static_cast<uint32_t>(n * bank[i].inv_p) <= bank[i].lim_p) {
            return p;
        }
    }
    return 0u;
}

static inline uint32_t late_owner_odd(
    uint32_t n,
    const PrimeBankDiv* bank,
    size_t head_len,
    size_t tail_len
) {
    for (size_t i = head_len; i < tail_len; ++i) {
        if (bank[i].p_sq > static_cast<uint64_t>(n)) break;
        if (static_cast<uint32_t>(n * bank[i].inv_p) <= bank[i].lim_p) {
            return bank[i].p;
        }
    }
    return n;
}

static int run_point_mode(
    const std::vector<PrimeBankDiv>& bank,
    uint32_t E,
    uint32_t C3,
    uint32_t p0,
    uint32_t sqrtE
) {
    const uint64_t p0_sq = static_cast<uint64_t>(p0) * static_cast<uint64_t>(p0);
    const uint32_t half_E = E / 2u;
    const uint32_t e_mod6 = E % 6u;

    size_t head_len = 0;
    while (head_len < bank.size() && bank[head_len].p <= C3) ++head_len;
    size_t tail_len = head_len;
    while (tail_len < bank.size() && bank[tail_len].p <= sqrtE) ++tail_len;
    const PrimeBankDiv* bptr = bank.data();

    // Full [7, E/2] carrier & single-arm rough counts
    uint64_t R_L_raw = 0, L_raw = 0, R_U_raw = 0, U_raw = 0;
    uint64_t S_c = 0, S_c_lean = 0, L_cd = 0, U_cd = 0, P2_P2 = 0, W_PAPA = 0;
    uint64_t W_chi_plus = 0, W_chi_minus = 0;
    uint64_t disk_ok = 0, amgm_ok = 0, L_z2 = 0, p2p2_z2_lo = 0;
    uint64_t diag_q1_eq_q2 = 0, diag_q1_dvd_E = 0, coprime_q1_ne_q2 = 0;
    uint64_t cross_u1_eq_q2 = 0, cross_q1_eq_u2 = 0, cross_u1_eq_u2 = 0;
    uint64_t z1_z1 = 0, z1_z2 = 0;

    // Extremis [7, p0^2) counts & full 6-cardinality OMC + chiral counts
    uint64_t W_win_ext = 0, P_low_ext = 0, P_up_ext = 0, A_miss_ext = 0, CC_ext = 0;
    uint64_t S_c_ext = 0, S_c_ext_lean = 0, S_c_ext_head_primes = 0;
    uint64_t L_cd_ext = 0, U_cd_ext = 0, U_cd_ext_lean = 0, W_ext = 0, W_ext_lean = 0;
    uint64_t S_c_ext_plus = 0, S_c_ext_minus = 0;
    uint64_t U_cd_ext_plus = 0, U_cd_ext_minus = 0;
    uint64_t W_ext_plus = 0, W_ext_minus = 0;
    uint64_t R_U_ext = 0, U_raw_ext = 0;
    uint64_t R_U_ext_rail = 0, U_raw_ext_rail = 0;
    uint64_t gpf_dbl_ext = 0;

    std::vector<uint64_t> ext_hits(tail_len, 0);
    std::vector<uint64_t> upper_hits_plow(tail_len, 0);
    std::vector<uint64_t> n_r_ext(tail_len, 0);
    std::vector<uint8_t> in_sc_ext(tail_len, 0);

    std::vector<uint32_t> sc_ext_xs;
    std::vector<uint32_t> plow_ext_xs;

    std::vector<int32_t> p_to_idx(sqrtE + 1u, -1);
    for (size_t i = 0; i < tail_len; ++i) {
        p_to_idx[bank[i].p] = static_cast<int32_t>(i);
    }

    const uint32_t num_odd = (half_E >= 7u) ? ((half_E - 7u) / 2u + 1u) : 0u;
    const uint64_t two_q_sq_thresh = static_cast<uint64_t>(E);

    #pragma omp parallel
    {
        uint64_t l_R_L_raw = 0, l_L_raw = 0, l_R_U_raw = 0, l_U_raw = 0;
        uint64_t l_S_c = 0, l_S_c_lean = 0, l_L_cd = 0, l_U_cd = 0, l_P2_P2 = 0, l_W_PAPA = 0;
        uint64_t l_W_chi_plus = 0, l_W_chi_minus = 0;
        uint64_t l_disk_ok = 0, l_amgm_ok = 0, l_L_z2 = 0, l_p2p2_z2_lo = 0;
        uint64_t l_diag_q1_eq_q2 = 0, l_diag_q1_dvd_E = 0, l_coprime_q1_ne_q2 = 0;
        uint64_t l_cross_u1_eq_q2 = 0, l_cross_q1_eq_u2 = 0, l_cross_u1_eq_u2 = 0;
        uint64_t l_z1_z1 = 0, l_z1_z2 = 0;

        uint64_t l_W_win_ext = 0, l_P_low_ext = 0, l_P_up_ext = 0, l_A_miss_ext = 0, l_CC_ext = 0;
        uint64_t l_S_c_ext = 0, l_S_c_ext_lean = 0, l_S_c_ext_head_primes = 0;
        uint64_t l_L_cd_ext = 0, l_U_cd_ext = 0, l_U_cd_ext_lean = 0, l_W_ext = 0, l_W_ext_lean = 0;
        uint64_t l_S_c_ext_plus = 0, l_S_c_ext_minus = 0;
        uint64_t l_U_cd_ext_plus = 0, l_U_cd_ext_minus = 0;
        uint64_t l_W_ext_plus = 0, l_W_ext_minus = 0;
        uint64_t l_R_U_ext = 0, l_U_raw_ext = 0;
        uint64_t l_R_U_ext_rail = 0, l_U_raw_ext_rail = 0;
        uint64_t l_gpf_dbl_ext = 0;

        std::vector<uint64_t> l_ext_hits(tail_len, 0);
        std::vector<uint64_t> l_upper_hits_plow(tail_len, 0);
        std::vector<uint64_t> l_n_r_ext(tail_len, 0);
        std::vector<uint8_t> l_in_sc_ext(tail_len, 0);
        std::vector<uint32_t> l_sc_ext_xs;
        std::vector<uint32_t> l_plow_ext_xs;

        #pragma omp for schedule(static)
        for (uint32_t k = 0; k < num_odd; ++k) {
            const uint32_t x = 7u + 2u * k;
            const uint32_t y = E - x;
            const bool in_ext = (static_cast<uint64_t>(x) < p0_sq);

            const uint32_t hx = proper_head_owner_odd(x, bptr, head_len);
            const uint32_t hy = proper_head_owner_odd(y, bptr, head_len);
            const bool x_rgh = (hx == 0u);
            const bool y_rgh = (hy == 0u);

            uint32_t ox = hx;
            uint32_t oy = hy;
            bool x_prime = false;
            bool y_prime = false;

            if (x_rgh) {
                ++l_R_L_raw;
                ox = late_owner_odd(x, bptr, head_len, tail_len);
                x_prime = (ox == x);
                if (!x_prime) ++l_L_raw;
            }
            if (y_rgh) {
                ++l_R_U_raw;
                oy = late_owner_odd(y, bptr, head_len, tail_len);
                y_prime = (oy == y);
                if (!y_prime) ++l_U_raw;
                if (in_ext) {
                    ++l_R_U_ext;
                    if (!y_prime) ++l_U_raw_ext;
                    if (admissible_mod6(y, e_mod6)) {
                        ++l_R_U_ext_rail;
                        if (!y_prime) ++l_U_raw_ext_rail;
                    }
                }
            }

            if (in_ext) {
                ++l_W_win_ext;
                if (x_prime) {
                    ++l_P_low_ext;
                    l_plow_ext_xs.push_back(x);
                    if (!y_prime) {
                        int32_t uy_idx = p_to_idx[oy];
                        if (uy_idx >= 0) ++l_upper_hits_plow[static_cast<size_t>(uy_idx)];
                    }
                }
                if (y_prime) ++l_P_up_ext;
                if (x_prime && !y_prime) ++l_A_miss_ext;
                if (!x_prime && !y_prime) ++l_CC_ext;

                if (!(x_prime && y_prime)) {
                    uint32_t stage_p = 0u;
                    if (!x_prime && !y_prime) {
                        stage_p = (ox < oy) ? ox : oy;
                    } else if (!x_prime) {
                        stage_p = ox;
                    } else {
                        stage_p = oy;
                    }
                    int32_t idx = p_to_idx[stage_p];
                    if (idx >= 0) ++l_ext_hits[static_cast<size_t>(idx)];
                }
            }

            if (x_rgh && y_rgh) {
                ++l_S_c;
                const bool x_strict = (x > C3);
                if (x_strict) ++l_S_c_lean;
                if (!x_prime) {
                    ++l_L_cd;
                    if (2ULL * static_cast<uint64_t>(ox) * static_cast<uint64_t>(ox) > two_q_sq_thresh) {
                        ++l_L_z2;
                    }
                }
                if (!y_prime) ++l_U_cd;
                if (x_prime && y_prime) {
                    ++l_W_PAPA;
                    if ((x & 3u) == 1u) ++l_W_chi_plus; else ++l_W_chi_minus;
                }
                if (!x_prime && !y_prime) {
                    ++l_P2_P2;
                    const uint64_t q1 = ox;
                    const uint64_t q2 = oy;
                    const uint64_t u1 = x / ox;
                    const uint64_t u2 = y / oy;
                    if (q1 * q1 + q2 * q2 <= two_q_sq_thresh) ++l_disk_ok;
                    if (2ULL * q1 * q2 <= two_q_sq_thresh) ++l_amgm_ok;
                    if (2ULL * q1 * q1 > two_q_sq_thresh) ++l_p2p2_z2_lo;
                    if (q1 == q2) {
                        ++l_diag_q1_eq_q2;
                        if (E % ox == 0u) ++l_diag_q1_dvd_E;
                    } else {
                        ++l_coprime_q1_ne_q2;
                    }
                    if (u1 == q2) ++l_cross_u1_eq_q2;
                    if (q1 == u2) ++l_cross_q1_eq_u2;
                    if (u1 == u2) ++l_cross_u1_eq_u2;
                    if (2ULL * q2 * q2 <= two_q_sq_thresh) ++l_z1_z1; else ++l_z1_z2;
                }

                if (in_ext) {
                    ++l_S_c_ext;
                    l_sc_ext_xs.push_back(x);
                    if (x <= sqrtE) {
                        int32_t xidx = p_to_idx[x];
                        if (xidx >= 0) l_in_sc_ext[static_cast<size_t>(xidx)] = 1u;
                    }
                    const bool is_plus = ((x & 3u) == 1u);
                    if (is_plus) ++l_S_c_ext_plus; else ++l_S_c_ext_minus;
                    if (x_strict) ++l_S_c_ext_lean; else ++l_S_c_ext_head_primes;
                    if (!x_prime) ++l_L_cd_ext;
                    if (!y_prime) {
                        ++l_U_cd_ext;
                        if (is_plus) ++l_U_cd_ext_plus; else ++l_U_cd_ext_minus;
                        if (x_strict) ++l_U_cd_ext_lean;
                        // Record exact late-prime divisors of y = q1 * q2 (y < p0^3 => semiprime)
                        int32_t q1_idx = p_to_idx[oy];
                        if (q1_idx >= 0) ++l_n_r_ext[static_cast<size_t>(q1_idx)];
                        const uint32_t q2 = y / oy;
                        if (q2 > oy && q2 <= sqrtE) {
                            ++l_gpf_dbl_ext;
                            int32_t q2_idx = p_to_idx[q2];
                            if (q2_idx >= 0) ++l_n_r_ext[static_cast<size_t>(q2_idx)];
                        }
                    }
                    if (x_prime && y_prime) {
                        ++l_W_ext;
                        if (is_plus) ++l_W_ext_plus; else ++l_W_ext_minus;
                        if (x_strict) ++l_W_ext_lean;
                    }
                }
            }
        }

        #pragma omp critical
        {
            R_L_raw += l_R_L_raw; L_raw += l_L_raw; R_U_raw += l_R_U_raw; U_raw += l_U_raw;
            S_c += l_S_c; S_c_lean += l_S_c_lean; L_cd += l_L_cd; U_cd += l_U_cd;
            P2_P2 += l_P2_P2; W_PAPA += l_W_PAPA;
            W_chi_plus += l_W_chi_plus; W_chi_minus += l_W_chi_minus;
            disk_ok += l_disk_ok; amgm_ok += l_amgm_ok; L_z2 += l_L_z2; p2p2_z2_lo += l_p2p2_z2_lo;
            diag_q1_eq_q2 += l_diag_q1_eq_q2; diag_q1_dvd_E += l_diag_q1_dvd_E;
            coprime_q1_ne_q2 += l_coprime_q1_ne_q2;
            cross_u1_eq_q2 += l_cross_u1_eq_q2; cross_q1_eq_u2 += l_cross_q1_eq_u2; cross_u1_eq_u2 += l_cross_u1_eq_u2;
            z1_z1 += l_z1_z1; z1_z2 += l_z1_z2;

            W_win_ext += l_W_win_ext; P_low_ext += l_P_low_ext; P_up_ext += l_P_up_ext;
            A_miss_ext += l_A_miss_ext; CC_ext += l_CC_ext;
            S_c_ext += l_S_c_ext; S_c_ext_lean += l_S_c_ext_lean; S_c_ext_head_primes += l_S_c_ext_head_primes;
            L_cd_ext += l_L_cd_ext; U_cd_ext += l_U_cd_ext; U_cd_ext_lean += l_U_cd_ext_lean;
            W_ext += l_W_ext; W_ext_lean += l_W_ext_lean;
            S_c_ext_plus += l_S_c_ext_plus; S_c_ext_minus += l_S_c_ext_minus;
            U_cd_ext_plus += l_U_cd_ext_plus; U_cd_ext_minus += l_U_cd_ext_minus;
            W_ext_plus += l_W_ext_plus; W_ext_minus += l_W_ext_minus;
            R_U_ext += l_R_U_ext; U_raw_ext += l_U_raw_ext;
            R_U_ext_rail += l_R_U_ext_rail; U_raw_ext_rail += l_U_raw_ext_rail;
            gpf_dbl_ext += l_gpf_dbl_ext;

            for (size_t i = 0; i < tail_len; ++i) {
                ext_hits[i] += l_ext_hits[i];
                upper_hits_plow[i] += l_upper_hits_plow[i];
                n_r_ext[i] += l_n_r_ext[i];
                if (l_in_sc_ext[i]) in_sc_ext[i] = 1u;
            }
            sc_ext_xs.insert(sc_ext_xs.end(), l_sc_ext_xs.begin(), l_sc_ext_xs.end());
            plow_ext_xs.insert(plow_ext_xs.end(), l_plow_ext_xs.begin(), l_plow_ext_xs.end());
        }
    }

    // Independent direct evaluation of Lean #169 mirroredGram G_{0,0}(S_c_ext, E, q)
    // AND unscreened [5, sqrt(E)] N_R^{unscr}(q) on P_low_ext for EFT-OFF #169 kill-switch.
    std::vector<int64_t> g00_direct(tail_len, 0);
    std::vector<uint64_t> n_r_unscr(tail_len, 0);

    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < tail_len; ++i) {
        const uint32_t q = bank[i].p;
        const uint32_t inv_q = bank[i].inv_p;
        const uint32_t lim_q = bank[i].lim_p;
        if (i >= head_len) {
            int64_t acc = 0;
            const int64_t qm1 = static_cast<int64_t>(q) - 1LL;
            for (uint32_t x : sc_ext_xs) {
                const bool dx = (static_cast<uint32_t>(x * inv_q) <= lim_q);
                const bool dy = (static_cast<uint32_t>((E - x) * inv_q) <= lim_q);
                const int64_t bx = dx ? qm1 : -1LL;
                const int64_t by = dy ? qm1 : -1LL;
                acc += bx * by;
            }
            g00_direct[i] = acc;
        }
        if (q >= 5u) {
            uint64_t cnt = 0;
            for (uint32_t x : plow_ext_xs) {
                if (static_cast<uint32_t>((E - x) * inv_q) <= lim_q) ++cnt;
            }
            n_r_unscr[i] = cnt;
        }
    }

    // Emit compact deterministic JSON on stdout
    std::cout << "{";
    std::cout << "\"E\":" << E << ",\"C_3\":" << C3 << ",\"p_0\":" << p0 << ",\"sqrt_E\":" << sqrtE << ",";
    std::cout << "\"R_L_raw\":" << R_L_raw << ",\"L_raw\":" << L_raw
              << ",\"R_U_raw\":" << R_U_raw << ",\"U_raw\":" << U_raw << ",";
    std::cout << "\"S_c\":" << S_c << ",\"S_c_lean\":" << S_c_lean
              << ",\"L_cd\":" << L_cd << ",\"U_cd\":" << U_cd
              << ",\"P2_P2\":" << P2_P2 << ",\"W_PAPA\":" << W_PAPA
              << ",\"W_chi_plus\":" << W_chi_plus << ",\"W_chi_minus\":" << W_chi_minus << ",";
    std::cout << "\"disk_ok\":" << disk_ok << ",\"amgm_ok\":" << amgm_ok
              << ",\"L_z2\":" << L_z2 << ",\"p2p2_z2_lo\":" << p2p2_z2_lo
              << ",\"diag_q1_eq_q2\":" << diag_q1_eq_q2 << ",\"diag_q1_dvd_E\":" << diag_q1_dvd_E
              << ",\"coprime_q1_ne_q2\":" << coprime_q1_ne_q2
              << ",\"cross_u1_eq_q2\":" << cross_u1_eq_q2
              << ",\"cross_q1_eq_u2\":" << cross_q1_eq_u2
              << ",\"cross_u1_eq_u2\":" << cross_u1_eq_u2
              << ",\"z1_z1\":" << z1_z1 << ",\"z1_z2\":" << z1_z2 << ",";
    std::cout << "\"W_win_ext\":" << W_win_ext << ",\"P_low_ext\":" << P_low_ext
              << ",\"P_up_ext\":" << P_up_ext << ",\"A_miss_ext\":" << A_miss_ext
              << ",\"CC_ext\":" << CC_ext << ",";
    std::cout << "\"S_c_ext\":" << S_c_ext << ",\"S_c_ext_lean\":" << S_c_ext_lean
              << ",\"S_c_ext_head_primes\":" << S_c_ext_head_primes
              << ",\"L_cd_ext\":" << L_cd_ext << ",\"U_cd_ext\":" << U_cd_ext
              << ",\"U_cd_ext_lean\":" << U_cd_ext_lean
              << ",\"W_ext\":" << W_ext << ",\"W_ext_lean\":" << W_ext_lean << ",";
    std::cout << "\"S_c_ext_plus\":" << S_c_ext_plus << ",\"S_c_ext_minus\":" << S_c_ext_minus
              << ",\"U_cd_ext_plus\":" << U_cd_ext_plus << ",\"U_cd_ext_minus\":" << U_cd_ext_minus
              << ",\"W_ext_plus\":" << W_ext_plus << ",\"W_ext_minus\":" << W_ext_minus << ",";
    std::cout << "\"R_U_ext\":" << R_U_ext << ",\"U_raw_ext\":" << U_raw_ext
              << ",\"R_U_ext_rail\":" << R_U_ext_rail << ",\"U_raw_ext_rail\":" << U_raw_ext_rail
              << ",\"gpf_dbl_ext\":" << gpf_dbl_ext << ",";
    std::cout << "\"ext_hits\":[";
    for (size_t i = 0; i < tail_len; ++i) {
        if (i) std::cout << ",";
        std::cout << "[" << bank[i].p << "," << ext_hits[i] << "]";
    }
    std::cout << "],\"upper_hits_plow\":[";
    for (size_t i = 0; i < tail_len; ++i) {
        if (i) std::cout << ",";
        std::cout << "[" << bank[i].p << "," << upper_hits_plow[i] << "]";
    }
    std::cout << "],\"late_gram_rows\":[";
    bool first_g = true;
    for (size_t i = head_len; i < tail_len; ++i) {
        if (!first_g) std::cout << ",";
        first_g = false;
        std::cout << "[" << bank[i].p << "," << n_r_ext[i] << ","
                  << static_cast<int>(in_sc_ext[i]) << "," << g00_direct[i] << "]";
    }
    std::cout << "],\"unscr_nr_5_sqE\":[";
    bool first_u = true;
    for (size_t i = 0; i < tail_len; ++i) {
        if (bank[i].p < 5u) continue;
        if (!first_u) std::cout << ",";
        first_u = false;
        std::cout << "[" << bank[i].p << "," << n_r_unscr[i] << "]";
    }
    std::cout << "]}\n";
    return 0;
}

static int run_chain_mode(
    const std::vector<PrimeBankDiv>& bank,
    uint32_t E0,
    uint32_t C3,
    uint32_t p0,
    uint32_t K_max
) {
    const uint32_t p0_sq = p0 * p0;
    const uint32_t E_end = E0 + 12u * (K_max - 1u);
    const uint32_t e_mod6 = E0 % 6u;
    uint32_t sqrt_end = 0;
    {
        uint64_t r = 1;
        while ((r + 1) * (r + 1) <= E_end) ++r;
        sqrt_end = static_cast<uint32_t>(r);
    }

    size_t head_len = 0;
    while (head_len < bank.size() && bank[head_len].p <= C3) ++head_len;
    size_t tail_len = head_len;
    while (tail_len < bank.size() && bank[tail_len].p <= sqrt_end) ++tail_len;
    const PrimeBankDiv* bptr = bank.data();

    std::vector<uint32_t> ext_primes;
    for (uint32_t x = 7u; x < p0_sq; x += 2u) {
        if (min_owner_odd_bank(x, bptr, tail_len) == x) {
            ext_primes.push_back(x);
        }
    }

    const uint32_t y_min = E0 - (p0_sq - 2u);
    const uint32_t y_max = E_end - 7u;
    const uint32_t y_count = (y_max - y_min) / 2u + 1u;

    std::vector<uint32_t> win_owner(y_count, 0u);
    #pragma omp parallel for schedule(static)
    for (uint32_t idx = 0; idx < y_count; ++idx) {
        const uint32_t y = y_min + 2u * idx;
        const uint32_t hy = proper_head_owner_odd(y, bptr, head_len);
        if (hy != 0u) {
            win_owner[idx] = hy;
        } else {
            win_owner[idx] = late_owner_odd(y, bptr, head_len, tail_len);
        }
    }

    std::vector<uint32_t> pref_rgh(y_count + 1u, 0u);
    std::vector<uint32_t> pref_comp(y_count + 1u, 0u);
    std::vector<uint32_t> pref_rgh_rail(y_count + 1u, 0u);
    std::vector<uint32_t> pref_comp_rail(y_count + 1u, 0u);
    for (uint32_t idx = 0; idx < y_count; ++idx) {
        const uint32_t y = y_min + 2u * idx;
        const uint32_t ow = win_owner[idx];
        const bool rgh = (ow > C3);
        const bool comp = rgh && (ow < y);
        const bool on_rail = rgh && admissible_mod6(y, e_mod6);
        pref_rgh[idx + 1u] = pref_rgh[idx] + (rgh ? 1u : 0u);
        pref_comp[idx + 1u] = pref_comp[idx] + (comp ? 1u : 0u);
        pref_rgh_rail[idx + 1u] = pref_rgh_rail[idx] + (on_rail ? 1u : 0u);
        pref_comp_rail[idx + 1u] = pref_comp_rail[idx] + ((on_rail && comp) ? 1u : 0u);
    }

    struct StepRow {
        uint32_t j, E;
        uint32_t S_c_ext, S_c_ext_lean, U_cd_ext, U_cd_ext_lean, W_ext, W_ext_lean;
        uint32_t S_c_ext_plus, S_c_ext_minus, U_cd_ext_plus, U_cd_ext_minus, W_ext_plus, W_ext_minus;
        uint32_t R_U_ext, U_raw_ext, R_U_ext_rail, U_raw_ext_rail;
    };
    std::vector<StepRow> rows(K_max);

    #pragma omp parallel for schedule(static)
    for (uint32_t j = 0; j < K_max; ++j) {
        const uint32_t Ej = E0 + 12u * j;
        StepRow r{};
        r.j = j;
        r.E = Ej;
        const uint32_t lo_idx = (Ej - p0_sq + 2u - y_min) / 2u;
        const uint32_t hi_idx = (Ej - 7u - y_min) / 2u + 1u;
        r.R_U_ext = pref_rgh[hi_idx] - pref_rgh[lo_idx];
        r.U_raw_ext = pref_comp[hi_idx] - pref_comp[lo_idx];
        r.R_U_ext_rail = pref_rgh_rail[hi_idx] - pref_rgh_rail[lo_idx];
        r.U_raw_ext_rail = pref_comp_rail[hi_idx] - pref_comp_rail[lo_idx];

        for (uint32_t x : ext_primes) {
            const uint32_t y = Ej - x;
            const uint32_t ow = win_owner[(y - y_min) / 2u];
            if (ow <= C3) continue;
            const bool is_plus = ((x & 3u) == 1u);
            const bool x_strict = (x > C3);
            const bool y_prime = (ow == y);
            ++r.S_c_ext;
            if (is_plus) ++r.S_c_ext_plus; else ++r.S_c_ext_minus;
            if (x_strict) ++r.S_c_ext_lean;
            if (y_prime) {
                ++r.W_ext;
                if (is_plus) ++r.W_ext_plus; else ++r.W_ext_minus;
                if (x_strict) ++r.W_ext_lean;
            } else {
                ++r.U_cd_ext;
                if (is_plus) ++r.U_cd_ext_plus; else ++r.U_cd_ext_minus;
                if (x_strict) ++r.U_cd_ext_lean;
            }
        }
        rows[j] = r;
    }

    uint64_t hit_pairs_35 = 0, coblocks_35_all = 0;
    uint64_t hit_pairs_c3 = 0, coblocks_c3_all = 0;
    uint64_t hit_pairs_max = 0, coblocks_max_in_band = 0, coblocks_max_above_K = 0;
    uint64_t coblocks_max_lag_eq_q = 0;
    const uint32_t K_c3 = std::min(C3, K_max);

    #pragma omp parallel for schedule(static) \
        reduction(+:hit_pairs_35,coblocks_35_all,hit_pairs_c3,coblocks_c3_all, \
                    hit_pairs_max,coblocks_max_in_band,coblocks_max_above_K,coblocks_max_lag_eq_q)
    for (size_t pi = 0; pi < ext_primes.size(); ++pi) {
        const uint32_t x = ext_primes[pi];
        struct HitRec { uint32_t j; uint32_t q; uint32_t u; };
        std::vector<HitRec> hits;
        hits.reserve(K_max / 3u);
        for (uint32_t j = 0; j < K_max; ++j) {
            const uint32_t y = E0 + 12u * j - x;
            const uint32_t ow = win_owner[(y - y_min) / 2u];
            if (ow > C3 && ow < y) {
                hits.push_back({j, ow, y / ow});
            }
        }
        const size_t nh = hits.size();
        for (size_t a = 0; a < nh; ++a) {
            for (size_t b = a + 1; b < nh; ++b) {
                const uint32_t ja = hits[a].j;
                const uint32_t jb = hits[b].j;
                const uint32_t qa = hits[a].q, ua = hits[a].u;
                const uint32_t qb = hits[b].q, ub = hits[b].u;
                uint32_t shared_q = 0u;
                if (qa == qb || qa == ub) shared_q = qa;
                else if (ua == qb || ua == ub) shared_q = ua;

                ++hit_pairs_max;
                if (shared_q != 0u) {
                    if (shared_q <= K_max) {
                        ++coblocks_max_in_band;
                        if ((jb - ja) % shared_q == 0u) ++coblocks_max_lag_eq_q;
                    } else {
                        ++coblocks_max_above_K;
                    }
                }
                if (jb < 35u) {
                    ++hit_pairs_35;
                    if (shared_q != 0u) ++coblocks_35_all;
                }
                if (jb < K_c3) {
                    ++hit_pairs_c3;
                    if (shared_q != 0u) ++coblocks_c3_all;
                }
            }
        }
    }

    std::cout << "{";
    std::cout << "\"E0\":" << E0 << ",\"C_3\":" << C3 << ",\"p_0\":" << p0
              << ",\"K_max\":" << K_max << ",\"K_c3\":" << K_c3
              << ",\"active_ext_primes\":" << ext_primes.size() << ",";
    std::cout << "\"coblock_audit\":{"
              << "\"hit_pairs_K35\":" << hit_pairs_35
              << ",\"coblocks_K35_all\":" << coblocks_35_all
              << ",\"hit_pairs_Kc3\":" << hit_pairs_c3
              << ",\"coblocks_Kc3_all\":" << coblocks_c3_all
              << ",\"hit_pairs_Kmax\":" << hit_pairs_max
              << ",\"coblocks_Kmax_q_in_C3_to_Kmax\":" << coblocks_max_in_band
              << ",\"coblocks_Kmax_q_gt_Kmax\":" << coblocks_max_above_K
              << ",\"coblocks_Kmax_lag_div_q_exact\":" << coblocks_max_lag_eq_q
              << "},";
    std::cout << "\"steps\":[";
    for (uint32_t j = 0; j < K_max; ++j) {
        const auto& r = rows[j];
        if (j) std::cout << ",";
        std::cout << "[" << r.j << "," << r.E << ","
                  << r.S_c_ext << "," << r.S_c_ext_lean << ","
                  << r.U_cd_ext << "," << r.U_cd_ext_lean << ","
                  << r.W_ext << "," << r.W_ext_lean << ","
                  << r.S_c_ext_plus << "," << r.S_c_ext_minus << ","
                  << r.U_cd_ext_plus << "," << r.U_cd_ext_minus << ","
                  << r.W_ext_plus << "," << r.W_ext_minus << ","
                  << r.R_U_ext << "," << r.U_raw_ext << ","
                  << r.R_U_ext_rail << "," << r.U_raw_ext_rail << "]";
    }
    std::cout << "]}\n";
    return 0;
}

int main(int argc, char** argv) {
    if (argc < 7) {
        std::cerr << "Usage: t2_gb_extremis_kernel <point|chain> <prime_bank.bin> <E> <C3> <p0> <arg6>\n";
        return 2;
    }
    const std::string mode = argv[1];
    const auto bank = load_prime_bank(argv[2]);
    const uint32_t E = static_cast<uint32_t>(std::stoul(argv[3]));
    const uint32_t C3 = static_cast<uint32_t>(std::stoul(argv[4]));
    const uint32_t p0 = static_cast<uint32_t>(std::stoul(argv[5]));
    const uint32_t arg6 = static_cast<uint32_t>(std::stoul(argv[6]));
    if (mode == "point") {
        return run_point_mode(bank, E, C3, p0, arg6);
    }
    if (mode == "chain") {
        return run_chain_mode(bank, E, C3, p0, arg6);
    }
    std::cerr << "Unknown mode: " << mode << "\n";
    return 2;
}
"""


def compile_cpp_helper(prime_bank: Sequence[int]) -> Tuple[Path, Path]:
    """Compile zero-sieve `#171` C++17 helper strictly inside `/tmp/v329_t2_gb`."""
    TMP_BUILD_DIR.mkdir(parents=True, exist_ok=True)
    src_path = TMP_BUILD_DIR / "t2_gb_extremis_kernel.cpp"
    bin_path = TMP_BUILD_DIR / "t2_gb_extremis_kernel"
    bank_path = TMP_BUILD_DIR / "prime_bank_171.bin"

    src_path.write_text(CPP_KERNEL_SOURCE, encoding="utf-8")
    with open(bank_path, "wb") as fh:
        fh.write(struct.pack("<I", len(prime_bank)))
        fh.write(struct.pack(f"<{len(prime_bank)}I", *prime_bank))

    cmd = [
        "g++",
        "-O3",
        "-std=c++17",
        "-fopenmp",
        str(src_path),
        "-o",
        str(bin_path),
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"C++17 compile failed: {proc.stderr}")
    return bin_path, bank_path


def run_cpp_point(
    bin_path: Path, bank_path: Path, E: int, C3: int, p0: int, sqrt_E: int
) -> Dict[str, Any]:
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "4"
    proc = subprocess.run(
        [str(bin_path), "point", str(bank_path), str(E), str(C3), str(p0), str(sqrt_E)],
        capture_output=True,
        text=True,
        env=env,
        check=True,
    )
    return json.loads(proc.stdout)


def run_cpp_chain(
    bin_path: Path, bank_path: Path, E0: int, C3: int, p0: int, K_max: int
) -> Dict[str, Any]:
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "4"
    proc = subprocess.run(
        [str(bin_path), "chain", str(bank_path), str(E0), str(C3), str(p0), str(K_max)],
        capture_output=True,
        text=True,
        env=env,
        check=True,
    )
    return json.loads(proc.stdout)


def admissible_mod6_py(y: int, e_mod6: int) -> bool:
    r = y % 6
    if e_mod6 == 0:
        return r == 1 or r == 5
    if e_mod6 == 2:
        return r == 1
    return r == 5


def exact_fraction_sum(terms: Sequence[Fraction]) -> Fraction:
    """Balanced binary-tree exact `Fraction` sum (100% bit-exact, avoids O(n^2) gcd blowup)."""
    if not terms:
        return Fraction(0)
    cur = list(terms)
    while len(cur) > 1:
        nxt: List[Fraction] = []
        n = len(cur)
        for i in range(0, n - 1, 2):
            nxt.append(cur[i] + cur[i + 1])
        if n & 1:
            nxt.append(cur[-1])
        cur = nxt
    return cur[0]


# ---------------------------------------------------------------------------
# Engine A: Direct Space #1 `EFTSpace` Independent Python Verifier (E <= 10M)
# ---------------------------------------------------------------------------


def evaluate_point_via_space1(
    space: EFTSpace, E: int, C3: int, p0: int, sqrt_E: int, odd_primes_to_sqrt: Sequence[int]
) -> Dict[str, Any]:
    """Direct Space #1 mmap evaluation of full `[7, E/2]` & Extremis `[7, p_0^2)` (no C++)."""
    p0_sq = p0 * p0
    half_E = E // 2
    e_mod6 = E % 6

    R_L_raw = L_raw = R_U_raw = U_raw = 0
    S_c = S_c_lean = L_cd = U_cd = P2_P2 = W_PAPA = 0
    W_chi_plus = W_chi_minus = 0
    disk_ok = amgm_ok = L_z2 = p2p2_z2_lo = 0
    diag_q1_eq_q2 = diag_q1_dvd_E = coprime_q1_ne_q2 = 0
    cross_u1_eq_q2 = cross_q1_eq_u2 = cross_u1_eq_u2 = 0
    z1_z1 = z1_z2 = 0

    W_win_ext = P_low_ext = P_up_ext = A_miss_ext = CC_ext = 0
    S_c_ext = S_c_ext_lean = S_c_ext_head_primes = 0
    L_cd_ext = U_cd_ext = U_cd_ext_lean = W_ext = W_ext_lean = 0
    S_c_ext_plus = S_c_ext_minus = 0
    U_cd_ext_plus = U_cd_ext_minus = 0
    W_ext_plus = W_ext_minus = 0
    R_U_ext = U_raw_ext = 0
    R_U_ext_rail = U_raw_ext_rail = 0
    gpf_dbl_ext = 0

    ext_hits_map: Dict[int, int] = {p: 0 for p in odd_primes_to_sqrt}
    upper_hits_plow_map: Dict[int, int] = {p: 0 for p in odd_primes_to_sqrt}
    late_primes = [p for p in odd_primes_to_sqrt if p > C3]
    n_r_ext_map: Dict[int, int] = {p: 0 for p in late_primes}
    in_sc_ext_map: Dict[int, int] = {p: 0 for p in late_primes}
    n_r_unscr_map: Dict[int, int] = {p: 0 for p in odd_primes_to_sqrt if p >= 5}
    sc_ext_xs: List[int] = []
    plow_ext_xs: List[int] = []

    min_ow = space.min_owner
    for x in range(7, half_E + 1, 2):
        y = E - x
        in_ext = x < p0_sq
        ox = min_ow(x)
        oy = min_ow(y)
        x_prime = (ox == x)
        y_prime = (oy == y)
        x_rgh = x_prime or (ox > C3)
        y_rgh = y_prime or (oy > C3)

        if x_rgh:
            R_L_raw += 1
            if not x_prime:
                L_raw += 1
        if y_rgh:
            R_U_raw += 1
            if not y_prime:
                U_raw += 1
            if in_ext:
                R_U_ext += 1
                if not y_prime:
                    U_raw_ext += 1
                if admissible_mod6_py(y, e_mod6):
                    R_U_ext_rail += 1
                    if not y_prime:
                        U_raw_ext_rail += 1

        if in_ext:
            W_win_ext += 1
            if x_prime:
                P_low_ext += 1
                plow_ext_xs.append(x)
                if not y_prime:
                    upper_hits_plow_map[oy] += 1
            if y_prime:
                P_up_ext += 1
            if x_prime and not y_prime:
                A_miss_ext += 1
            if not x_prime and not y_prime:
                CC_ext += 1
            if not (x_prime and y_prime):
                if not x_prime and not y_prime:
                    stage_p = ox if ox < oy else oy
                elif not x_prime:
                    stage_p = ox
                else:
                    stage_p = oy
                ext_hits_map[stage_p] += 1

        if x_rgh and y_rgh:
            S_c += 1
            x_strict = x > C3
            if x_strict:
                S_c_lean += 1
            if not x_prime:
                L_cd += 1
                if 2 * ox * ox > E:
                    L_z2 += 1
            if not y_prime:
                U_cd += 1
            if x_prime and y_prime:
                W_PAPA += 1
                if (x & 3) == 1:
                    W_chi_plus += 1
                else:
                    W_chi_minus += 1
            if not x_prime and not y_prime:
                P2_P2 += 1
                u1 = x // ox
                u2 = y // oy
                if ox * ox + oy * oy <= E:
                    disk_ok += 1
                if 2 * ox * oy <= E:
                    amgm_ok += 1
                if 2 * ox * ox > E:
                    p2p2_z2_lo += 1
                if ox == oy:
                    diag_q1_eq_q2 += 1
                    if E % ox == 0:
                        diag_q1_dvd_E += 1
                else:
                    coprime_q1_ne_q2 += 1
                if u1 == oy:
                    cross_u1_eq_q2 += 1
                if ox == u2:
                    cross_q1_eq_u2 += 1
                if u1 == u2:
                    cross_u1_eq_u2 += 1
                if 2 * oy * oy <= E:
                    z1_z1 += 1
                else:
                    z1_z2 += 1

            if in_ext:
                S_c_ext += 1
                sc_ext_xs.append(x)
                if x in in_sc_ext_map:
                    in_sc_ext_map[x] = 1
                is_plus = (x & 3) == 1
                if is_plus:
                    S_c_ext_plus += 1
                else:
                    S_c_ext_minus += 1
                if x_strict:
                    S_c_ext_lean += 1
                else:
                    S_c_ext_head_primes += 1
                if not x_prime:
                    L_cd_ext += 1
                if not y_prime:
                    U_cd_ext += 1
                    if is_plus:
                        U_cd_ext_plus += 1
                    else:
                        U_cd_ext_minus += 1
                    if x_strict:
                        U_cd_ext_lean += 1
                    n_r_ext_map[oy] += 1
                    q2 = y // oy
                    if q2 > oy and q2 <= sqrt_E:
                        gpf_dbl_ext += 1
                        n_r_ext_map[q2] += 1
                if x_prime and y_prime:
                    W_ext += 1
                    if is_plus:
                        W_ext_plus += 1
                    else:
                        W_ext_minus += 1
                    if x_strict:
                        W_ext_lean += 1

    # Direct #169 mirroredGram G_{0,0}(S_c_ext, E, q) & unscreened N_R^{unscr}(q) via Space #1
    for x in plow_ext_xs:
        for pf, _ in space.factorize(E - x):
            if pf in n_r_unscr_map:
                n_r_unscr_map[pf] += 1

    # Direct sum_{x in S_c_ext} depthBand(q, 0, x) * depthBand(q, 0, E - x) using Space #1 factors
    # Each x in S_c_ext is prime and y = E - x is C3-rough (<= 2 late prime factors <= sqrtE)
    g00_direct_map: Dict[int, int] = {q: S_c_ext for q in late_primes}
    for x in sc_ext_xs:
        y = E - x
        # Collect late primes <= sqrtE dividing x or y
        dx_set = {x} if x in g00_direct_map else set()
        dy_set = {pf for pf, _ in space.factorize(y) if pf in g00_direct_map}
        for q in dx_set | dy_set:
            bx = (q - 1) if (q in dx_set) else -1
            by = (q - 1) if (q in dy_set) else -1
            # Adjust from baseline (-1)*(-1) = +1
            g00_direct_map[q] += (bx * by) - 1

    return {
        "E": E,
        "C_3": C3,
        "p_0": p0,
        "sqrt_E": sqrt_E,
        "R_L_raw": R_L_raw,
        "L_raw": L_raw,
        "R_U_raw": R_U_raw,
        "U_raw": U_raw,
        "S_c": S_c,
        "S_c_lean": S_c_lean,
        "L_cd": L_cd,
        "U_cd": U_cd,
        "P2_P2": P2_P2,
        "W_PAPA": W_PAPA,
        "W_chi_plus": W_chi_plus,
        "W_chi_minus": W_chi_minus,
        "disk_ok": disk_ok,
        "amgm_ok": amgm_ok,
        "L_z2": L_z2,
        "p2p2_z2_lo": p2p2_z2_lo,
        "diag_q1_eq_q2": diag_q1_eq_q2,
        "diag_q1_dvd_E": diag_q1_dvd_E,
        "coprime_q1_ne_q2": coprime_q1_ne_q2,
        "cross_u1_eq_q2": cross_u1_eq_q2,
        "cross_q1_eq_u2": cross_q1_eq_u2,
        "cross_u1_eq_u2": cross_u1_eq_u2,
        "z1_z1": z1_z1,
        "z1_z2": z1_z2,
        "W_win_ext": W_win_ext,
        "P_low_ext": P_low_ext,
        "P_up_ext": P_up_ext,
        "A_miss_ext": A_miss_ext,
        "CC_ext": CC_ext,
        "S_c_ext": S_c_ext,
        "S_c_ext_lean": S_c_ext_lean,
        "S_c_ext_head_primes": S_c_ext_head_primes,
        "L_cd_ext": L_cd_ext,
        "U_cd_ext": U_cd_ext,
        "U_cd_ext_lean": U_cd_ext_lean,
        "W_ext": W_ext,
        "W_ext_lean": W_ext_lean,
        "S_c_ext_plus": S_c_ext_plus,
        "S_c_ext_minus": S_c_ext_minus,
        "U_cd_ext_plus": U_cd_ext_plus,
        "U_cd_ext_minus": U_cd_ext_minus,
        "W_ext_plus": W_ext_plus,
        "W_ext_minus": W_ext_minus,
        "R_U_ext": R_U_ext,
        "U_raw_ext": U_raw_ext,
        "R_U_ext_rail": R_U_ext_rail,
        "U_raw_ext_rail": U_raw_ext_rail,
        "gpf_dbl_ext": gpf_dbl_ext,
        "ext_hits": [[p, ext_hits_map[p]] for p in odd_primes_to_sqrt],
        "upper_hits_plow": [[p, upper_hits_plow_map[p]] for p in odd_primes_to_sqrt],
        "late_gram_rows": [
            [q, n_r_ext_map[q], in_sc_ext_map[q], g00_direct_map[q]] for q in late_primes
        ],
        "unscr_nr_5_sqE": [
            [p, n_r_unscr_map[p]] for p in odd_primes_to_sqrt if p >= 5
        ],
    }


def evaluate_chain_via_space1(
    space: EFTSpace, E0: int, C3: int, p0: int, K_max: int
) -> List[Tuple[int, ...]]:
    """Direct Space #1 Extremis `J1` `+12` chain evaluator for bit-exact parity (`E_end <= 10M`)."""
    p0_sq = p0 * p0
    e_mod6 = E0 % 6
    ext_primes = space.primes_in_range(7, p0_sq - 1)
    y_min = E0 - (p0_sq - 2)
    y_max = E0 + 12 * (K_max - 1) - 7
    y_count = (y_max - y_min) // 2 + 1
    min_ow = space.min_owner

    win_owner = [min_ow(y_min + 2 * i) for i in range(y_count)]
    pref_rgh = [0] * (y_count + 1)
    pref_comp = [0] * (y_count + 1)
    pref_rgh_rail = [0] * (y_count + 1)
    pref_comp_rail = [0] * (y_count + 1)
    for i in range(y_count):
        y = y_min + 2 * i
        ow = win_owner[i]
        rgh = ow > C3
        comp = rgh and (ow < y)
        on_rail = rgh and admissible_mod6_py(y, e_mod6)
        pref_rgh[i + 1] = pref_rgh[i] + (1 if rgh else 0)
        pref_comp[i + 1] = pref_comp[i] + (1 if comp else 0)
        pref_rgh_rail[i + 1] = pref_rgh_rail[i] + (1 if on_rail else 0)
        pref_comp_rail[i + 1] = pref_comp_rail[i] + (1 if (on_rail and comp) else 0)

    out: List[Tuple[int, ...]] = []
    for j in range(K_max):
        Ej = E0 + 12 * j
        lo_idx = (Ej - p0_sq + 2 - y_min) // 2
        hi_idx = (Ej - 7 - y_min) // 2 + 1
        R_U_ext = pref_rgh[hi_idx] - pref_rgh[lo_idx]
        U_raw_ext = pref_comp[hi_idx] - pref_comp[lo_idx]
        R_U_ext_rail = pref_rgh_rail[hi_idx] - pref_rgh_rail[lo_idx]
        U_raw_ext_rail = pref_comp_rail[hi_idx] - pref_comp_rail[lo_idx]
        S_c_ext = S_c_ext_lean = U_cd_ext = U_cd_ext_lean = W_ext = W_ext_lean = 0
        S_p = S_m = U_p = U_m = W_p = W_m = 0
        for x in ext_primes:
            y = Ej - x
            ow = win_owner[(y - y_min) // 2]
            if ow <= C3:
                continue
            is_plus = (x & 3) == 1
            x_strict = x > C3
            y_prime = ow == y
            S_c_ext += 1
            if is_plus:
                S_p += 1
            else:
                S_m += 1
            if x_strict:
                S_c_ext_lean += 1
            if y_prime:
                W_ext += 1
                if is_plus:
                    W_p += 1
                else:
                    W_m += 1
                if x_strict:
                    W_ext_lean += 1
            else:
                U_cd_ext += 1
                if is_plus:
                    U_p += 1
                else:
                    U_m += 1
                if x_strict:
                    U_cd_ext_lean += 1
        out.append(
            (
                j,
                Ej,
                S_c_ext,
                S_c_ext_lean,
                U_cd_ext,
                U_cd_ext_lean,
                W_ext,
                W_ext_lean,
                S_p,
                S_m,
                U_p,
                U_m,
                W_p,
                W_m,
                R_U_ext,
                U_raw_ext,
                R_U_ext_rail,
                U_raw_ext_rail,
            )
        )
    return out


# ---------------------------------------------------------------------------
# T2-P2-1: Exact-Q `#169` Extremis Zero-Mean Gram & Cauchy-Schwarz Receiver
# ---------------------------------------------------------------------------


def eval_gram169_weighted_cs_exact_Q(
    E: int,
    p0_sq: int,
    S_c_ext: int,
    U_cd_ext: int,
    P_low_ext: int,
    gpf_dbl_ext: int,
    late_gram_rows: Sequence[Sequence[int]],
    unscr_nr_5_sqE: Sequence[Sequence[int]],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """Exact-`Q` verification of `#169` Extremis zero-mean Gram, pure-`Q` CS receiver & EFT-OFF kill-switch."""
    S_q = Fraction(S_c_ext)
    S_sq = S_c_ext * S_c_ext

    sum_n_r_all = 0
    u_cd_dvd_E = 0
    g00_nondiv_exact_count = 0
    g00_div_exact_count = 0
    g00_mismatch_count = 0
    late_div_primes_checked: List[int] = []

    h_late_terms: List[Fraction] = []
    e169_num_terms: List[Fraction] = []
    d_r_sum_terms: List[Fraction] = []

    for q, n_r, in_sc, g00_dir in late_gram_rows:
        sum_n_r_all += n_r
        if E % q == 0:
            late_div_primes_checked.append(q)
            u_cd_dvd_E += n_r
            # Exact diagonal identity when q | E: G_{0,0} = |S| + q*(q - 2)*1_{q in S}
            expected_g00 = S_c_ext + q * (q - 2) * in_sc
            if g00_dir == expected_g00 and n_r == in_sc:
                g00_div_exact_count += 1
            else:
                g00_mismatch_count += 1
        else:
            # Exact #169 zero-mean identity:
            # G_{0,0}(S_c_ext, E, q) == -q * |S_c_ext| * d_R_ext(q) - q * 1_{q in S_c_ext}
            d_r_q = Fraction(n_r, S_c_ext) - Fraction(1, q)
            rhs_q = -Fraction(q) * S_q * d_r_q - Fraction(q * in_sc)
            if rhs_q == Fraction(g00_dir):
                g00_nondiv_exact_count += 1
            else:
                g00_mismatch_count += 1
            h_late_terms.append(Fraction(1, q))
            num_sq = (q * n_r - S_c_ext) ** 2
            e169_num_terms.append(Fraction(num_sq, q))
            d_r_sum_terms.append(d_r_q)

    op_counts["gram169_extremis_exact_Q_prime_checks"] += len(late_gram_rows)
    op_counts["gram169_cs_receiver_exact_Q_evals"] += 1

    nr_conservation_exact = (U_cd_ext + gpf_dbl_ext == sum_n_r_all)
    H_late = exact_fraction_sum(h_late_terms)
    E169_w = exact_fraction_sum(e169_num_terms) / Fraction(S_sq)
    d_r_sum = exact_fraction_sum(d_r_sum_terms)
    dvd_frac = Fraction(u_cd_dvd_E, S_c_ext)

    # Pure-Q square-root-free Cauchy-Schwarz Lean certificate (zero R/C):
    # Precondition 1: H_late + U_{cd, q|E} / |S_c_ext| < 1
    # Precondition 2: H_late * E_{169,w} < (1 - H_late - U_{cd, q|E} / |S_c_ext|)^2
    slack_q = Fraction(1) - H_late - dvd_frac
    lhs_sq_q = H_late * E169_w
    rhs_sq_q = slack_q * slack_q
    pure_Q_cs_certified = (slack_q > 0) and (lhs_sq_q < rhs_sq_q)
    # Exact pure-Q Cauchy-Schwarz inequality check: (sum d_R)^2 <= H_late * E169_w
    cs_ineq_holds_exact = (d_r_sum * d_r_sum <= lhs_sq_q)
    # Exact implied cover upper bound (float diagnostic for readability)
    cs_cover_ub_float = float(H_late) + math.sqrt(float(lhs_sq_q)) + float(dvd_frac)
    e169_crit_local = float(rhs_sq_q / H_late) if H_late > 0 else 0.0

    # Paired EFT-OFF #169 kill-switches:
    # (1) Unscreened [5, sqrt(E)] weighted-Gram energy on P_low_ext (all primes in [7, p_0^2))
    h_unscr_terms: List[Fraction] = []
    e_unscr_num_terms: List[Fraction] = []
    P_sq = P_low_ext * P_low_ext
    for p_u, nr_u in unscr_nr_5_sqE:
        if E % p_u == 0:
            continue
        h_unscr_terms.append(Fraction(1, p_u))
        diff_u = p_u * nr_u - P_low_ext
        e_unscr_num_terms.append(Fraction(diff_u * diff_u, p_u))
    H_unscr = exact_fraction_sum(h_unscr_terms)
    E169_unscr = exact_fraction_sum(e_unscr_num_terms) / Fraction(P_sq)
    unscr_precond_pass = (H_unscr < Fraction(1))
    unscr_cs_cover_ub = float(H_unscr) + math.sqrt(float(H_unscr * E169_unscr))

    # (2) Classical Large-Sieve upper bound (p_0^2 + E) / |S_c_ext| on E_{169,w}
    large_sieve_cap_q = Fraction(p0_sq + E, S_c_ext)
    large_sieve_lhs_sq_q = H_late * large_sieve_cap_q
    large_sieve_cert_pass = (slack_q > 0) and (large_sieve_lhs_sq_q < rhs_sq_q)
    large_sieve_cs_cover_ub = float(H_late) + math.sqrt(float(large_sieve_lhs_sq_q)) + float(dvd_frac)

    eft_on_beats_169_off = (
        pure_Q_cs_certified
        and (not unscr_precond_pass)
        and (unscr_cs_cover_ub >= 1.0)
        and (not large_sieve_cert_pass)
        and (large_sieve_cs_cover_ub >= 1.0)
    )

    return {
        "gpf_dbl_ext": gpf_dbl_ext,
        "sum_N_R_ext_all_late": sum_n_r_all,
        "U_cd_ext_plus_gpf_dbl_eq_sum_NR_exact": nr_conservation_exact,
        "U_cd_dvd_E_ext": u_cd_dvd_E,
        "late_div_primes_checked": late_div_primes_checked,
        "g00_nondiv_exact_count": g00_nondiv_exact_count,
        "g00_div_exact_count": g00_div_exact_count,
        "g00_mismatch_count": g00_mismatch_count,
        "g00_all_exact": (g00_mismatch_count == 0),
        "H_late_float": round(float(H_late), 6),
        "E169_w_float": round(float(E169_w), 6),
        "E169_w_below_asymp_087177": (float(E169_w) < ASYMP_E169_CRIT),
        "E169_crit_local_float": round(e169_crit_local, 6),
        "pure_Q_slack_float": round(float(slack_q), 6),
        "pure_Q_lhs_H_times_E169_float": round(float(lhs_sq_q), 6),
        "pure_Q_rhs_slack_sq_float": round(float(rhs_sq_q), 6),
        "pure_Q_cs_ineq_exact": cs_ineq_holds_exact,
        "pure_Q_sqfree_cs_certified": pure_Q_cs_certified,
        "cs_cover_ub_float": round(cs_cover_ub_float, 6),
        "eft_off_169_ablation": {
            "unscreened_5_sqE_H_float": round(float(H_unscr), 6),
            "unscreened_5_sqE_E169_w_float": round(float(E169_unscr), 6),
            "unscreened_5_sqE_precond_H_lt_1": unscr_precond_pass,
            "unscreened_5_sqE_cs_cover_ub": round(unscr_cs_cover_ub, 6),
            "large_sieve_cap_float": round(float(large_sieve_cap_q), 6),
            "large_sieve_pure_Q_certified": large_sieve_cert_pass,
            "large_sieve_cs_cover_ub": round(large_sieve_cs_cover_ub, 6),
            "eft_on_beats_both_169_off": eft_on_beats_169_off,
        },
        "all_169_checks_ok": (
            nr_conservation_exact
            and g00_mismatch_count == 0
            and cs_ineq_holds_exact
            and pure_Q_cs_certified
            and eft_on_beats_169_off
        ),
    }


# ---------------------------------------------------------------------------
# T2-P2-2: Exact-Q Signed OMC Telescopes (Full Window + B2 3 Upper-Arm Lenses)
# ---------------------------------------------------------------------------


def factorize_via_bank(n: int, prime_bank: Sequence[int]) -> List[Tuple[int, int]]:
    """Zero-sieve factorization using `#171` prime bank."""
    tmp = n
    facs: List[Tuple[int, int]] = []
    for p in prime_bank:
        if p * p > tmp:
            break
        if tmp % p == 0:
            e = 0
            while tmp % p == 0:
                tmp //= p
                e += 1
            facs.append((p, e))
    if tmp > 1:
        facs.append((tmp, 1))
    return facs


def eval_prime_conditioned_telescope_exact_Q(
    E: int,
    C3: int,
    P_low_ext: int,
    W_ext: int,
    upper_hits_plow: Sequence[Sequence[int]],
    p_lambert: int,
    half_sqrt: int,
    head_cut: int = 19,
) -> Dict[str, Any]:
    """Exact-`Q` Prime-Conditioned `1/(p - 1)` Upper-Arm Telescope with 5-band Lambert split."""
    primes_sorted = [int(p) for p, _ in upper_hits_plow]
    hits_by_p = {int(p): int(h) for p, h in upper_hits_plow}
    surv_before: Dict[int, int] = {}
    rate_by_p: Dict[int, Fraction] = {}

    cur = P_low_ext
    for p in primes_sorted:
        surv_before[p] = cur
        cur -= hits_by_p[p]
        rate_by_p[p] = Fraction(0) if (E % p == 0) else Fraction(1, p - 1)

    suffix_weight: Dict[int, Fraction] = {}
    acc = Fraction(1)
    for p in reversed(primes_sorted):
        suffix_weight[p] = acc
        acc *= (Fraction(1) - rate_by_p[p])

    A_cond = Fraction(P_low_ext) * acc
    head_terms: List[Fraction] = []
    cube_terms: List[Fraction] = []
    mid_lo_terms: List[Fraction] = []
    mid_hi_terms: List[Fraction] = []
    z2_terms: List[Fraction] = []

    for p in primes_sorted:
        delta_p = Fraction(hits_by_p[p]) - rate_by_p[p] * Fraction(surv_before[p])
        term = suffix_weight[p] * delta_p
        if p <= head_cut:
            head_terms.append(term)
        elif p <= C3:
            cube_terms.append(term)
        elif p <= p_lambert:
            mid_lo_terms.append(term)
        elif p <= half_sqrt:
            mid_hi_terms.append(term)
        else:
            z2_terms.append(term)

    b_head = exact_fraction_sum(head_terms)
    b_cube = exact_fraction_sum(cube_terms)
    b_mid_lo = exact_fraction_sum(mid_lo_terms)
    b_mid_hi = exact_fraction_sum(mid_hi_terms)
    b_z2 = exact_fraction_sum(z2_terms)
    b_mid = b_mid_lo + b_mid_hi
    total_D = b_head + b_cube + b_mid + b_z2

    exact_ok = (A_cond - total_D == Fraction(W_ext)) and (cur == W_ext)
    return {
        "p_lambert_cutoff": p_lambert,
        "A_cond_float": round(float(A_cond), 6),
        "head_float": round(float(b_head), 6),
        "cube_float": round(float(b_cube), 6),
        "mid_lo_float": round(float(b_mid_lo), 6),
        "mid_hi_float": round(float(b_mid_hi), 6),
        "mid_semiprime_float": round(float(b_mid), 6),
        "zone2_upper_tail_float": round(float(b_z2), 6),
        "total_D_float": round(float(total_D), 6),
        "D_over_A_cond": round(float(total_D / A_cond), 6),
        "cube_helps_neg": (b_cube < 0),
        "mid_lo_helps_neg": (b_mid_lo < 0),
        "mid_hi_adverse_pos": (b_mid_hi > 0),
        "z2_adverse_pos": (b_z2 > 0),
        "A_minus_D_exact_eq_W_ext": exact_ok,
    }


def eval_extremis_telescope_exact_Q(
    E: int,
    C3: int,
    W_win_ext: int,
    P_low_ext: int,
    S_c_ext: int,
    U_cd_ext: int,
    W_ext: int,
    ext_hits_pairs: Sequence[Sequence[int]],
    upper_hits_plow: Sequence[Sequence[int]],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """Evaluate all exact-`Q` Extremis telescopes:
    - Pass-1 full-window `W_win_ext` (`bilateral_nu_1_2` + fixed `extremis_single_arm_tail_nu`)
    - Pass-2 `B2` upper-arm lenses from `P_low_ext`/`S_c_ext`:
      `standard_nu_over_p`, `prime_conditioned_1_over_pm1` (with Lambert split), `post_c3_tail`.
    """
    half_sqrt = isqrt_exact(E // 2)
    p_lambert = int(E ** ALPHA_TEL_STAR)

    # 1. Full-window [7, p0^2) odd carrier W_win_ext (with HM1 T2-P2-2 late-divisor fix!)
    hits_by_p: Dict[int, int] = {}
    surv_before_p: Dict[int, int] = {}
    nu_bilat: Dict[int, int] = {}
    nu_ext: Dict[int, int] = {}

    cur = W_win_ext
    surv_after_cube = None
    late_hits_sum = 0
    for p, h in ext_hits_pairs:
        hits_by_p[p] = h
        surv_before_p[p] = cur
        cur -= h
        if p <= C3:
            surv_after_cube = cur
        else:
            late_hits_sum += h
        nb = 1 if (E % p == 0) else 2
        nu_bilat[p] = nb
        # HM1 T2-P2-2 fix: for p > C3, q | E gives orbit cardinality 0 (not 1)!
        nu_ext[p] = nb if p <= C3 else (0 if E % p == 0 else 1)

    final_surv = cur
    op_counts["signed_omc_telescope_exact_Q_calls"] += 4
    bands_bilat = signed_omc_telescope_split(hits_by_p, surv_before_p, nu_bilat, E, head_cut=19)
    bands_ext = signed_omc_telescope_split(hits_by_p, surv_before_p, nu_ext, E, head_cut=19)

    prod_bilat = Fraction(1)
    prod_ext = Fraction(1)
    for p, _ in ext_hits_pairs:
        prod_bilat *= Fraction(p - nu_bilat[p], p)
        prod_ext *= Fraction(p - nu_ext[p], p)

    A_bilat = Fraction(W_win_ext) * prod_bilat
    A_ext = Fraction(W_win_ext) * prod_ext

    id_bilat_exact = (A_bilat - bands_bilat["total_D"] == Fraction(W_ext))
    id_ext_exact = (A_ext - bands_ext["total_D"] == Fraction(W_ext))
    checkpoint_ok = (
        surv_after_cube == S_c_ext
        and late_hits_sum == U_cd_ext
        and final_surv == W_ext
        and S_c_ext - U_cd_ext == W_ext
    )

    # 2. Upper-arm P_low_ext standard `nu_std / p` (`nu_std = 0` if p | E else 1)
    hits_u_all: Dict[int, int] = {}
    surv_u_all: Dict[int, int] = {}
    nu_u_all: Dict[int, int] = {}
    cur_u = P_low_ext
    surv_u_after_c3 = None
    for p, h in upper_hits_plow:
        hits_u_all[p] = h
        surv_u_all[p] = cur_u
        cur_u -= h
        if p <= C3:
            surv_u_after_c3 = cur_u
        nu_u_all[p] = 0 if (E % p == 0) else 1

    bands_std_u = signed_omc_telescope_split(hits_u_all, surv_u_all, nu_u_all, E, head_cut=19)
    prod_std_u = Fraction(1)
    for p, _ in upper_hits_plow:
        prod_std_u *= Fraction(p - nu_u_all[p], p)
    A_std_u = Fraction(P_low_ext) * prod_std_u
    id_std_u_exact = (A_std_u - bands_std_u["total_D"] == Fraction(W_ext)) and (surv_u_after_c3 == S_c_ext)

    # 3. Prime-Conditioned `1/(p - 1)` Upper-Arm Telescope with exact Lambert split
    cond_res = eval_prime_conditioned_telescope_exact_Q(
        E=E,
        C3=C3,
        P_low_ext=P_low_ext,
        W_ext=W_ext,
        upper_hits_plow=upper_hits_plow,
        p_lambert=p_lambert,
        half_sqrt=half_sqrt,
        head_cut=19,
    )
    op_counts["prime_conditioned_telescope_exact_Q_calls"] += 1

    # 4. Post-C3 Tail-Only Telescope starting from S_c_ext over C3 < p <= sqrt(E)
    tail_pairs = [(p, h) for p, h in upper_hits_plow if p > C3]
    hits_tail: Dict[int, int] = {}
    surv_tail: Dict[int, int] = {}
    nu_tail: Dict[int, int] = {}
    cur_t = S_c_ext
    for p, h in tail_pairs:
        hits_tail[p] = h
        surv_tail[p] = cur_t
        cur_t -= h
        nu_tail[p] = 0 if (E % p == 0) else 1
    bands_tail = signed_omc_telescope_split(hits_tail, surv_tail, nu_tail, E, head_cut=19)
    # Also compute exact mid_lo vs mid_hi split of post_c3_tail
    suffix_t: Dict[int, Fraction] = {}
    acc_t = Fraction(1)
    for p, _ in reversed(tail_pairs):
        suffix_t[p] = acc_t
        acc_t *= Fraction(p - nu_tail[p], p)
    A_tail = Fraction(S_c_ext) * acc_t
    t_mid_lo = exact_fraction_sum(
        [
            suffix_t[p] * (Fraction(hits_tail[p]) - Fraction(nu_tail[p], p) * Fraction(surv_tail[p]))
            for p, _ in tail_pairs
            if p <= p_lambert
        ]
    )
    t_mid_hi = exact_fraction_sum(
        [
            suffix_t[p] * (Fraction(hits_tail[p]) - Fraction(nu_tail[p], p) * Fraction(surv_tail[p]))
            for p, _ in tail_pairs
            if p_lambert < p <= half_sqrt
        ]
    )
    id_tail_exact = (
        A_tail - bands_tail["total_D"] == Fraction(W_ext)
        and t_mid_lo + t_mid_hi == bands_tail["mid_semiprime"]
        and cur_t == W_ext
    )

    def _band_summary(A_val: Fraction, bands: Dict[str, Fraction]) -> Dict[str, Any]:
        return {
            "A_ideal_float": round(float(A_val), 6),
            "head_float": round(float(bands["head"]), 6),
            "cube_float": round(float(bands["cube"]), 6),
            "mid_semiprime_float": round(float(bands["mid_semiprime"]), 6),
            "zone2_upper_tail_float": round(float(bands["zone2_upper_tail"]), 6),
            "total_D_float": round(float(bands["total_D"]), 6),
            "D_over_A": round(float(bands["total_D"] / A_val), 6),
            "A_minus_D_exact_eq_W_ext": (A_val - bands["total_D"] == Fraction(W_ext)),
            "head_hits": sum(h for p, h in ext_hits_pairs if p <= 19),
            "cube_hits": sum(h for p, h in ext_hits_pairs if 19 < p <= C3),
            "mid_semiprime_hits": sum(h for p, h in ext_hits_pairs if C3 < p <= half_sqrt),
            "zone2_upper_tail_hits": sum(h for p, h in ext_hits_pairs if p > half_sqrt),
        }

    return {
        "W_win_ext": W_win_ext,
        "P_low_ext": P_low_ext,
        "survivors_after_cube": surv_after_cube,
        "late_hits_sum": late_hits_sum,
        "final_survivors": final_surv,
        "checkpoint_exact_ok": checkpoint_ok,
        "bilateral_nu_1_2": _band_summary(A_bilat, bands_bilat),
        "extremis_single_arm_tail_nu": _band_summary(A_ext, bands_ext),
        "upper_arm_standard_nu_over_p": {
            "A_std_float": round(float(A_std_u), 6),
            "head_float": round(float(bands_std_u["head"]), 6),
            "cube_float": round(float(bands_std_u["cube"]), 6),
            "mid_semiprime_float": round(float(bands_std_u["mid_semiprime"]), 6),
            "zone2_upper_tail_float": round(float(bands_std_u["zone2_upper_tail"]), 6),
            "total_D_float": round(float(bands_std_u["total_D"]), 6),
            "D_over_A_std": round(float(bands_std_u["total_D"] / A_std_u), 6),
            "A_minus_D_exact_eq_W_ext": id_std_u_exact,
        },
        "prime_conditioned_1_over_pm1": cond_res,
        "post_c3_tail": {
            "p_lambert_cutoff": p_lambert,
            "A_tail_float": round(float(A_tail), 6),
            "mid_lo_float": round(float(t_mid_lo), 6),
            "mid_hi_float": round(float(t_mid_hi), 6),
            "mid_semiprime_float": round(float(bands_tail["mid_semiprime"]), 6),
            "zone2_upper_tail_float": round(float(bands_tail["zone2_upper_tail"]), 6),
            "total_D_float": round(float(bands_tail["total_D"]), 6),
            "D_over_A_tail": round(float(bands_tail["total_D"] / A_tail), 6),
            "mid_lo_helps_neg": (t_mid_lo < 0),
            "mid_hi_adverse_pos": (t_mid_hi > 0),
            "z2_adverse_pos": (bands_tail["zone2_upper_tail"] > 0),
            "A_minus_D_exact_eq_W_ext": id_tail_exact,
        },
        "all_5_exact_Q_identities_ok": (
            id_bilat_exact
            and id_ext_exact
            and id_std_u_exact
            and cond_res["A_minus_D_exact_eq_W_ext"]
            and id_tail_exact
            and checkpoint_ok
        ),
    }


def eval_clamped_rho_eff_guard(
    raw: Dict[str, Any], op_counts: Dict[str, int]
) -> Dict[str, Any]:
    """Verify `v3.27-GUARD-GB-01` clamped `rho_eff = min(rho_ovl, 1)` 2D box monotonicity in exact `Q`."""
    lam_L = Fraction(raw["L_raw"], raw["R_L_raw"])
    lam_U = Fraction(raw["U_raw"], raw["R_U_raw"])
    S_c = raw["S_c"]
    L_cd = raw["L_cd"]
    U_cd = raw["U_cd"]
    P2_P2 = raw["P2_P2"]

    kappa_L = Fraction(L_cd, S_c) / lam_L
    kappa_U = Fraction(U_cd, S_c) / lam_U
    theta_ovl = Fraction(P2_P2, S_c)
    rho_ovl = Fraction(P2_P2 * S_c, L_cd * U_cd)
    rho_eff = rho_ovl if rho_ovl <= Fraction(1) else Fraction(1)

    op_counts["clamped_rho_eff_box_margin_calls"] += 4
    margin_emp = clamped_rho_eff_box_margin(lam_L, lam_U, rho_ovl, kappa_L, kappa_U)

    lL_f = float(lam_L)
    lU_f = float(lam_U)
    r_f = float(rho_ovl)
    reff_f = float(rho_eff)
    edge_cap = 1.0 / max(lL_f, lU_f)
    disc_clamped = (lL_f + lU_f) ** 2 - 4.0 * reff_f * lL_f * lU_f
    if reff_f > 0.0:
        quad_clamped_cap = ((lL_f + lU_f) - math.sqrt(max(0.0, disc_clamped))) / (2.0 * reff_f * lL_f * lU_f)
    else:
        quad_clamped_cap = 1.0 / (lL_f + lU_f)
    safe_box_cap = min(edge_cap, quad_clamped_cap)

    disc_unclamped = (lL_f + lU_f) ** 2 - 4.0 * r_f * lL_f * lU_f
    unclamped_root = None
    unclamped_overshoots_edge = False
    corner_0_K_at_unclamped = None
    if r_f > 1.0 and disc_unclamped >= 0.0:
        unclamped_root = ((lL_f + lU_f) - math.sqrt(disc_unclamped)) / (2.0 * r_f * lL_f * lU_f)
        unclamped_overshoots_edge = unclamped_root > edge_cap + 1e-12
        corner_0_K_at_unclamped = 1.0 - unclamped_root * max(lL_f, lU_f)

    K_test = Fraction(int(safe_box_cap * 1_000_000) - 1, 1_000_000)
    m_diag = clamped_rho_eff_box_margin(lam_L, lam_U, rho_ovl, K_test, K_test)
    m_edge_u = clamped_rho_eff_box_margin(lam_L, lam_U, rho_ovl, Fraction(0), K_test)
    m_edge_l = clamped_rho_eff_box_margin(lam_L, lam_U, rho_ovl, K_test, Fraction(0))
    box_monotone_ok = (margin_emp > 0 and m_diag > 0 and m_edge_u > 0 and m_edge_l > 0)

    inv_max_lam = Fraction(1) / max(lam_L, lam_U)
    corner_exact_zero_at_edge = (
        clamped_rho_eff_box_margin(lam_L, lam_U, rho_ovl, Fraction(0), inv_max_lam) == Fraction(0)
        if lam_U >= lam_L
        else clamped_rho_eff_box_margin(lam_L, lam_U, rho_ovl, inv_max_lam, Fraction(0)) == Fraction(0)
    )

    return {
        "lambda_L": round(lL_f, 6),
        "lambda_U": round(lU_f, 6),
        "lambda_sum": round(lL_f + lU_f, 6),
        "kappa_L": round(float(kappa_L), 6),
        "kappa_U": round(float(kappa_U), 6),
        "theta_ovl": round(float(theta_ovl), 6),
        "rho_ovl": round(r_f, 6),
        "rho_eff": round(reff_f, 6),
        "rho_gt_1_clamped": (rho_ovl > Fraction(1)),
        "kappa_crit_zero_ovl": round(1.0 / (lL_f + lU_f), 6),
        "kappa_crit_clamped_box_cap": round(safe_box_cap, 6),
        "edge_cap_inv_max_lam": round(edge_cap, 6),
        "discriminant_unclamped": round(disc_unclamped, 6),
        "unclamped_root": round(unclamped_root, 6) if unclamped_root is not None else None,
        "unclamped_overshoots_edge": unclamped_overshoots_edge,
        "corner_0_K_at_unclamped": round(corner_0_K_at_unclamped, 6) if corner_0_K_at_unclamped is not None else None,
        "margin_emp_clamped": round(float(margin_emp), 6),
        "corner_exact_zero_at_edge": corner_exact_zero_at_edge,
        "clamped_box_monotone_ok": box_monotone_ok,
    }


def compute_eft_off_point(
    E: int, raw: Dict[str, Any], odd_primes_to_sqrt: Sequence[int]
) -> Dict[str, Any]:
    """Compute paired `EFT-ON` vs `EFT-OFF` kill-switch metrics on a single even `E`."""
    unscreened_5_sqE = sum(
        (1.0 if (E % q == 0) else 2.0) / float(q)
        for q in odd_primes_to_sqrt
        if q >= 5
    )
    tot_comp = raw["L_raw"] + raw["U_raw"]
    crude_unsplit = (tot_comp / float(raw["R_L_raw"])) + (tot_comp / float(raw["R_U_raw"]))

    eft_on_ext_cover = raw["U_cd_ext"] / float(raw["S_c_ext"])
    eft_on_c3_union = (raw["L_cd"] + raw["U_cd"]) / float(raw["S_c"])
    eft_on_p2p2_net = (raw["L_cd"] + raw["U_cd"] - raw["P2_P2"]) / float(raw["S_c"])

    return {
        "eft_on_extremis_cover": round(eft_on_ext_cover, 6),
        "eft_on_extremis_pass": eft_on_ext_cover < 1.0,
        "eft_on_c3_union_cover": round(eft_on_c3_union, 6),
        "eft_on_c3_union_pass": eft_on_c3_union < 1.0,
        "eft_on_p2p2_net_cover": round(eft_on_p2p2_net, 6),
        "eft_on_p2p2_net_pass": eft_on_p2p2_net < 1.0,
        "eft_off_unscreened_5_sqE": round(unscreened_5_sqE, 6),
        "eft_off_unscreened_pass": unscreened_5_sqE < 1.0,
        "eft_off_crude_unsplit": round(crude_unsplit, 6),
        "eft_off_crude_unsplit_pass": crude_unsplit < 1.0,
        "eft_on_beats_both_off": (
            eft_on_ext_cover < 1.0 and unscreened_5_sqE >= 1.0 and crude_unsplit >= 1.0
        ),
    }


def summarize_chain_horizons(
    chain_raw: Dict[str, Any],
    horizons: Sequence[int],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """Compute exact `mean_K`, `kappa_fubini`, `delta_max(K)`, `Var_K`, `sqrt(K*Var_K)`
    for BOTH unconditioned `R_U_ext` and active-Mod-6-rail `R_U_ext^{rail}`."""
    steps = chain_raw["steps"]
    E0 = chain_raw["E0"]
    C3 = chain_raw["C_3"]
    p0 = chain_raw["p_0"]
    K_max = chain_raw["K_max"]
    arr, r12, sq_free = goldbach_three_mur_rail_class(E0)
    op_counts["three_mur_rail_class_calls"] += 1

    # Step fields:
    # 0:j, 1:E, 2:S_c_ext, 3:S_c_ext_lean, 4:U_cd_ext, 5:U_cd_ext_lean, 6:W_ext, 7:W_ext_lean,
    # 8:S_p, 9:S_m, 10:U_p, 11:U_m, 12:W_p, 13:W_m, 14:R_U_ext, 15:U_raw_ext,
    # 16:R_U_ext_rail, 17:U_raw_ext_rail
    kappas_full: List[float] = []
    kappas_lean: List[float] = []
    kappas_rail: List[float] = []
    kcrits: List[float] = []
    kcrits_rail: List[float] = []
    lam_us: List[float] = []
    lam_us_rail: List[float] = []
    all_cons_ok = True
    all_chiral_ok = True
    all_const_p0_ok = True
    all_bdry_zero_ok = True

    p0_sq = p0 * p0
    p0_cube = p0 * p0 * p0
    for row in steps:
        Ej = row[1]
        Sc, Scl, Uc, Ucl, W, Wl = row[2], row[3], row[4], row[5], row[6], row[7]
        Sp, Sm, Up, Um, Wp, Wm = row[8], row[9], row[10], row[11], row[12], row[13]
        RU, Uraw, RU_r, Uraw_r = row[14], row[15], row[16], row[17]

        if not (Sc == W + Uc and Scl == Wl + Ucl and W >= 1 and Wl >= 1):
            all_cons_ok = False
        if not (Sp == Wp + Up and Sm == Wm + Um and Sp + Sm == Sc and Wp + Wm == W and Up + Um == Uc):
            all_chiral_ok = False
        if not (icbrt_exact(Ej) == C3 and Ej < p0_cube):
            all_const_p0_ok = False
        if not (p0_sq <= Ej // 2):
            all_bdry_zero_ok = False

        lam_u = Uraw / float(RU)
        lam_u_r = Uraw_r / float(RU_r)
        lam_us.append(lam_u)
        lam_us_rail.append(lam_u_r)
        kappas_full.append((Uc / float(Sc)) / lam_u)
        kappas_lean.append((Ucl / float(Scl)) / lam_u)
        kappas_rail.append((Uc / float(Sc)) / lam_u_r)
        kcrits.append(1.0 / lam_u)
        kcrits_rail.append(1.0 / lam_u_r)

    op_counts["extremis_chain_evens_verified"] += len(steps)

    by_K: Dict[str, Any] = {}
    for K in horizons:
        if K > K_max:
            continue
        ks = kappas_full[:K]
        ks_lean = kappas_lean[:K]
        ks_rail = kappas_rail[:K]
        sub_rows = steps[:K]

        mean_K = sum(ks) / float(K)
        mean_K_lean = sum(ks_lean) / float(K)
        mean_K_rail = sum(ks_rail) / float(K)

        var_K = sum((kv - mean_K) ** 2 for kv in ks) / float(K)
        l2_to_linf_K = math.sqrt(float(K) * var_K)
        var_K_rail = sum((kv - mean_K_rail) ** 2 for kv in ks_rail) / float(K)
        l2_to_linf_rail_K = math.sqrt(float(K) * var_K_rail)

        sum_U = sum(r[4] for r in sub_rows)
        sum_S = sum(r[2] for r in sub_rows)
        sum_S_lam = sum(sub_rows[i][2] * lam_us[i] for i in range(K))
        sum_S_lam_r = sum(sub_rows[i][2] * lam_us_rail[i] for i in range(K))
        sum_RU = sum(r[14] for r in sub_rows)
        sum_Uraw = sum(r[15] for r in sub_rows)
        sum_RU_r = sum(r[16] for r in sub_rows)
        sum_Uraw_r = sum(r[17] for r in sub_rows)

        kappa_fubini = sum_U / sum_S_lam
        kappa_fubini_pooled = (sum_U / float(sum_S)) / (sum_Uraw / float(sum_RU))
        kappa_fubini_rail = sum_U / sum_S_lam_r
        kappa_fubini_rail_pooled = (sum_U / float(sum_S)) / (sum_Uraw_r / float(sum_RU_r))

        worst_pt = max(ks)
        min_pt = min(ks)
        worst_idx = ks.index(worst_pt)
        delta_max = max(abs(kv - mean_K) for kv in ks)
        delta_max_fub = max(abs(kv - kappa_fubini) for kv in ks)
        max_step_jump = max((abs(ks[i + 1] - ks[i]) for i in range(K - 1)), default=0.0)
        envelope = mean_K + delta_max
        min_kcrit = min(kcrits[:K])

        worst_pt_rail = max(ks_rail)
        min_pt_rail = min(ks_rail)
        delta_max_rail = max(abs(kv - mean_K_rail) for kv in ks_rail)
        envelope_rail = mean_K_rail + delta_max_rail
        min_kcrit_rail = min(kcrits_rail[:K])

        min_W = min(r[6] for r in sub_rows)
        max_abs_chiral_diff = max(abs(r[12] - r[13]) for r in sub_rows)

        by_K[str(K)] = {
            "K": K,
            "is_korial_mod35": (K % 35 == 0),
            "is_korial_mod385": (K % 385 == 0),
            "K_le_C3": (K <= C3),
            "mean_K_unw": round(mean_K, 6),
            "mean_K_lean": round(mean_K_lean, 6),
            "kappa_fubini": round(kappa_fubini, 6),
            "kappa_fubini_pooled": round(kappa_fubini_pooled, 6),
            "abs_err_mean_from_1": round(abs(mean_K - 1.0), 6),
            "abs_err_fubini_from_1": round(abs(kappa_fubini - 1.0), 6),
            "pointwise_worst_kappa_K": round(worst_pt, 6),
            "pointwise_worst_step_j": worst_idx,
            "pointwise_worst_E": sub_rows[worst_idx][1],
            "pointwise_min_kappa_K": round(min_pt, 6),
            "delta_max_K": round(delta_max, 6),
            "delta_max_fubini_K": round(delta_max_fub, 6),
            "max_step_jump_K": round(max_step_jump, 6),
            "Var_K": round(var_K, 8),
            "sqrt_K_Var_K_l2_linf": round(l2_to_linf_K, 6),
            "l2_linf_dominates_delta_max": (delta_max <= l2_to_linf_K + 1e-12),
            "pointwise_envelope_K": round(envelope, 6),
            "min_kappa_crit_ext_K": round(min_kcrit, 6),
            "worst_case_margin_K": round(min_kcrit - worst_pt, 6),
            "envelope_margin_K": round(min_kcrit - envelope, 6),
            # Active-Mod-6-rail reference metrics (B2 parity lens)
            "mean_K_rail": round(mean_K_rail, 6),
            "kappa_fubini_rail": round(kappa_fubini_rail, 6),
            "kappa_fubini_rail_pooled": round(kappa_fubini_rail_pooled, 6),
            "abs_err_mean_rail_from_1": round(abs(mean_K_rail - 1.0), 6),
            "abs_err_fubini_rail_from_1": round(abs(kappa_fubini_rail - 1.0), 6),
            "pointwise_worst_kappa_rail_K": round(worst_pt_rail, 6),
            "pointwise_min_kappa_rail_K": round(min_pt_rail, 6),
            "delta_max_rail_K": round(delta_max_rail, 6),
            "Var_K_rail": round(var_K_rail, 8),
            "sqrt_K_Var_K_rail_l2_linf": round(l2_to_linf_rail_K, 6),
            "l2_linf_rail_dominates_delta_max": (delta_max_rail <= l2_to_linf_rail_K + 1e-12),
            "pointwise_envelope_rail_K": round(envelope_rail, 6),
            "min_kappa_crit_ext_rail_K": round(min_kcrit_rail, 6),
            "l2_linf_rail_clears_headroom": (l2_to_linf_rail_K < (min_kcrit_rail - mean_K_rail)),
            "min_W_ext_K": min_W,
            "max_abs_chiral_diff_K": max_abs_chiral_diff,
            "chain_mean_strictly_below_worst": (K == 1 or mean_K < worst_pt),
            "envelope_strictly_below_crit": (envelope < min_kcrit and envelope_rail < min_kcrit_rail),
        }

    return {
        "rail": f"E_R{r12}",
        "arrangement": arr,
        "has_squarefree_subchannel": sq_free,
        "E0": E0,
        "E_end": E0 + 12 * (K_max - 1),
        "C_3": C3,
        "p_0": p0,
        "p_0_sq": p0_sq,
        "K_max": K_max,
        "active_ext_primes": chain_raw["active_ext_primes"],
        "all_conservation_ok": all_cons_ok,
        "all_chiral_conservation_ok": all_chiral_ok,
        "all_const_p0_ok": all_const_p0_ok,
        "all_bdry_ext_zero_ok": all_bdry_zero_ok,
        "coblock_audit": chain_raw["coblock_audit"],
        "by_K": by_K,
    }


# ---------------------------------------------------------------------------
# Main Pass-2 Independent Verification Driver
# ---------------------------------------------------------------------------


def main() -> int:
    op_counts: Dict[str, int] = {
        "space1_cardinal_reads": 0,
        "space1_prime_bank_reads": 0,
        "icbrt_exact_calls": 0,
        "extremis_sliver_spec_calls": 0,
        "three_mur_rail_class_calls": 0,
        "clamped_rho_eff_box_margin_calls": 0,
        "signed_omc_telescope_exact_Q_calls": 0,
        "prime_conditioned_telescope_exact_Q_calls": 0,
        "gram169_extremis_exact_Q_prime_checks": 0,
        "gram169_cs_receiver_exact_Q_evals": 0,
        "omc_defect_084_checks": 0,
        "qr_complement_borrow_084_checks": 0,
        "wave_shear_010_013_checks": 0,
        "lifted_163_shear_checks": 0,
        "reciprocal_084_rail_checks": 0,
        "cpp_prime_bank_point_evals": 0,
        "cpp_prime_bank_chain_evals": 0,
        "space1_bit_exact_point_parities": 0,
        "space1_bit_exact_chain_parities": 0,
        "extremis_chain_evens_verified": 0,
        "consecutive_plus2_r40a_checks": 0,
    }

    with EFTSpace() as space:
        prime_bank_10k = space.primes_in_range(2, 10010)
        shield_primes_5_47 = space.primes_in_range(5, 47)

        cpp_bin, cpp_bank = compile_cpp_helper(prime_bank_10k)

        # 1. Consecutive 10M hard unshielded bases across all 6 Mod-12 rails
        ten_m_hard_bases: List[Tuple[str, int]] = []
        for r12 in (0, 2, 4, 6, 8, 10):
            e = 9_995_392 - ((9_995_392 - r12) % 12)
            while any(e % p == 0 for p in shield_primes_5_47):
                e -= 12
            ten_m_hard_bases.append((f"10M_hard_E_R{r12}", e))

        # Non-consecutive extreme targets
        extreme_targets: List[Tuple[str, int]] = [
            ("pow2_20", 1 << 20),
            ("pow2_23", 1 << 23),
            ("pow2_26", 1 << 26),
            ("sawtooth_463cube_minus_11", 463**3 - 11),
            ("sawtooth_463cube_plus_1", 463**3 + 1),
            ("shielded_100M_99999990", 99_999_990),
        ]

        # v3.27-GUARD-GB-01 rho_ovl > 1 controls inside Space #1
        guard_gb01_controls: List[Tuple[str, int]] = [
            ("guard_gb01_E999954_overshoot", 999_954),
            ("guard_gb01_E999968_overshoot", 999_968),
            ("guard_gb01_E999996_diag_rho_gt1", 999_996),
        ]

        # T2-P2-1 Adversarial gpf_dbl_ext >= 1 targets via twin primes q1 < q2 <= sqrt(E) + prime x0 in [7, p0^2)
        # Near 10M (inside Space #1): 3119 * 3121 + 6247 = 9,740,646 (avoids 5..47)
        # Near 100M:                  9929 * 9931 + 19889 = 98,624,788 (avoids 5..47)
        adversarial_gpf_dbl_targets: List[Tuple[str, int]] = [
            ("adv_gpf_dbl_10M_3119x3121", 3119 * 3121 + 6247),
            ("adv_gpf_dbl_100M_9929x9931", 9929 * 9931 + 19889),
        ]

        all_point_specs: List[Tuple[str, str, int]] = (
            [("10M_hard_6rail", lbl, E) for lbl, E in ten_m_hard_bases]
            + [("nonconsec_extreme", lbl, E) for lbl, E in extreme_targets]
            + [("v327_guard_gb01_control", lbl, E) for lbl, E in guard_gb01_controls]
            + [("adversarial_gpf_dbl_stress", lbl, E) for lbl, E in adversarial_gpf_dbl_targets]
        )

        # 2. Evaluate All 17 Point Targets (Engine B + Bit-Exact Engine A Parity on 12/12 <= 10M)
        point_reports: List[Dict[str, Any]] = []
        all_point_checks_ok = True
        parity_checks_count = 0
        parity_all_exact = True

        for suite_name, label, E in all_point_specs:
            C3 = icbrt_exact(E)
            op_counts["icbrt_exact_calls"] += 1
            spec = extremis_sliver_spec(E, prime_bank_10k)
            op_counts["extremis_sliver_spec_calls"] += 1
            p0 = int(spec["p_0"])
            p0_sq = int(spec["p_0_sq"])
            sqrt_E = isqrt_exact(E)
            odd_primes_to_sqrt = [p for p in prime_bank_10k if 3 <= p <= sqrt_E]

            # Native #084 / #010-#013 / #163 spot checks
            _def = omc_defect(E, p0)
            _q_bor, _r_bor = qr_complement_borrow(p0, E, 7)
            assert _q_bor * p0 + _r_bor == E - 7
            _ws = wave_shear_quotient_witness(12, p0, E)
            assert 12 * _ws["t_wave"] + _ws["r_slot"] == p0 * _ws["u_cof"] + _ws["rem"] == E
            _ql, _rl = lifted_quotient_shear(E, 12, p0)
            assert _ql * (12 * p0) + _rl == E
            (_q_rec, _r_rec), (_d_rec, _r2_rec) = reciprocal_quotient_rail(E, p0)
            assert _q_rec * p0 + _r_rec == E and _r_rec == _r2_rec and _d_rec == p0
            op_counts["omc_defect_084_checks"] += 1
            op_counts["qr_complement_borrow_084_checks"] += 1
            op_counts["wave_shear_010_013_checks"] += 1
            op_counts["lifted_163_shear_checks"] += 1
            op_counts["reciprocal_084_rail_checks"] += 1

            cpp_raw = run_cpp_point(cpp_bin, cpp_bank, E, C3, p0, sqrt_E)
            op_counts["cpp_prime_bank_point_evals"] += 1

            space1_parity_exact = None
            if E <= space.limit_N:
                sp_raw = evaluate_point_via_space1(space, E, C3, p0, sqrt_E, odd_primes_to_sqrt)
                parity_checks_count += 1
                space1_parity_exact = (cpp_raw == sp_raw)
                if space1_parity_exact:
                    op_counts["space1_bit_exact_point_parities"] += 1
                else:
                    parity_all_exact = False
                    all_point_checks_ok = False

            facs = factorize_via_bank(E, prime_bank_10k)
            late_divs = [p for p, _ in facs if C3 < p <= sqrt_E]
            unshielded_5_47 = all(E % p != 0 for p in shield_primes_5_47)

            full_cons_ok = (
                cpp_raw["W_PAPA"] + cpp_raw["L_cd"] + cpp_raw["U_cd"]
                == cpp_raw["S_c"] + cpp_raw["P2_P2"]
                and cpp_raw["W_PAPA"] == cpp_raw["W_chi_plus"] + cpp_raw["W_chi_minus"]
            )
            ext_omc6_ok = (
                cpp_raw["P_low_ext"] == cpp_raw["W_ext"] + cpp_raw["A_miss_ext"]
                and cpp_raw["W_ext"]
                == cpp_raw["P_low_ext"] + cpp_raw["P_up_ext"] - cpp_raw["W_win_ext"] + cpp_raw["CC_ext"]
                and cpp_raw["L_cd_ext"] == 0
                and cpp_raw["S_c_ext"] == cpp_raw["W_ext"] + cpp_raw["U_cd_ext"]
                and cpp_raw["S_c_ext_lean"] == cpp_raw["W_ext_lean"] + cpp_raw["U_cd_ext_lean"]
                and cpp_raw["S_c_ext"] == cpp_raw["S_c_ext_lean"] + cpp_raw["S_c_ext_head_primes"]
            )
            ext_chiral_ok = (
                cpp_raw["S_c_ext_plus"] == cpp_raw["W_ext_plus"] + cpp_raw["U_cd_ext_plus"]
                and cpp_raw["S_c_ext_minus"] == cpp_raw["W_ext_minus"] + cpp_raw["U_cd_ext_minus"]
                and cpp_raw["W_ext"] == cpp_raw["W_ext_plus"] + cpp_raw["W_ext_minus"]
                and cpp_raw["S_c_ext"] == cpp_raw["S_c_ext_plus"] + cpp_raw["S_c_ext_minus"]
            )
            p2p2_geom_ok = (
                cpp_raw["disk_ok"] == cpp_raw["P2_P2"]
                and cpp_raw["amgm_ok"] == cpp_raw["P2_P2"]
                and cpp_raw["L_z2"] == 0
                and cpp_raw["p2p2_z2_lo"] == 0
                and cpp_raw["diag_q1_eq_q2"] == cpp_raw["diag_q1_dvd_E"]
                and cpp_raw["diag_q1_eq_q2"] + cpp_raw["coprime_q1_ne_q2"] == cpp_raw["P2_P2"]
                and ((len(late_divs) == 0) <= (cpp_raw["diag_q1_eq_q2"] == 0))
            )

            # T2-P2-1: Exact-Q #169 Extremis Zero-Mean Gram & Weighted-Gram CS Receiver
            gram169 = eval_gram169_weighted_cs_exact_Q(
                E=E,
                p0_sq=p0_sq,
                S_c_ext=cpp_raw["S_c_ext"],
                U_cd_ext=cpp_raw["U_cd_ext"],
                P_low_ext=cpp_raw["P_low_ext"],
                gpf_dbl_ext=cpp_raw["gpf_dbl_ext"],
                late_gram_rows=cpp_raw["late_gram_rows"],
                unscr_nr_5_sqE=cpp_raw["unscr_nr_5_sqE"],
                op_counts=op_counts,
            )

            # T2-P2-2: All 5 Exact-Q Signed OMC Telescopes on Extremis
            telescope = eval_extremis_telescope_exact_Q(
                E=E,
                C3=C3,
                W_win_ext=cpp_raw["W_win_ext"],
                P_low_ext=cpp_raw["P_low_ext"],
                S_c_ext=cpp_raw["S_c_ext"],
                U_cd_ext=cpp_raw["U_cd_ext"],
                W_ext=cpp_raw["W_ext"],
                ext_hits_pairs=cpp_raw["ext_hits"],
                upper_hits_plow=cpp_raw["upper_hits_plow"],
                op_counts=op_counts,
            )

            clamped_guard = eval_clamped_rho_eff_guard(cpp_raw, op_counts)

            # Both unconditioned R_U_ext AND active-Mod-6-rail R_U_ext^{rail}
            lam_U_ext_q = Fraction(cpp_raw["U_raw_ext"], cpp_raw["R_U_ext"])
            kappa_U_ext_q = Fraction(cpp_raw["U_cd_ext"], cpp_raw["S_c_ext"]) / lam_U_ext_q
            kappa_U_ext_lean_q = Fraction(cpp_raw["U_cd_ext_lean"], cpp_raw["S_c_ext_lean"]) / lam_U_ext_q
            kappa_crit_ext_q = Fraction(1) / lam_U_ext_q
            margin_ext_q = kappa_crit_ext_q - kappa_U_ext_q

            lam_U_ext_rail_q = Fraction(cpp_raw["U_raw_ext_rail"], cpp_raw["R_U_ext_rail"])
            kappa_U_ext_rail_q = Fraction(cpp_raw["U_cd_ext"], cpp_raw["S_c_ext"]) / lam_U_ext_rail_q
            kappa_crit_ext_rail_q = Fraction(1) / lam_U_ext_rail_q
            margin_ext_rail_q = kappa_crit_ext_rail_q - kappa_U_ext_rail_q
            rail_eq_uncond_on_3dvdE = (
                (E % 3 != 0)
                or (
                    cpp_raw["R_U_ext_rail"] == cpp_raw["R_U_ext"]
                    and cpp_raw["U_raw_ext_rail"] == cpp_raw["U_raw_ext"]
                )
            )

            ablation_pt = compute_eft_off_point(E, cpp_raw, odd_primes_to_sqrt)
            adv_gpf_ok = (suite_name != "adversarial_gpf_dbl_stress") or (cpp_raw["gpf_dbl_ext"] >= 1)

            target_ok = (
                bool(spec["below_midpoint"])
                and bool(spec["p_0_cube_gt_E"])
                and full_cons_ok
                and ext_omc6_ok
                and ext_chiral_ok
                and p2p2_geom_ok
                and rail_eq_uncond_on_3dvdE
                and gram169["all_169_checks_ok"]
                and telescope["all_5_exact_Q_identities_ok"]
                and clamped_guard["clamped_box_monotone_ok"]
                and (margin_ext_q > 0)
                and (margin_ext_rail_q > 0)
                and ablation_pt["eft_on_beats_both_off"]
                and adv_gpf_ok
                and (space1_parity_exact is not False)
            )
            if not target_ok:
                all_point_checks_ok = False

            point_reports.append(
                {
                    "suite": suite_name,
                    "label": label,
                    "E": E,
                    "rail": f"E_R{spec['r12']}",
                    "arrangement": spec["arrangement"],
                    "has_squarefree_subchannel": spec["has_squarefree_subchannel"],
                    "C_3": C3,
                    "p_0": p0,
                    "p_0_sq": p0_sq,
                    "p_0_cube_gt_E": spec["p_0_cube_gt_E"],
                    "below_midpoint": spec["below_midpoint"],
                    "unshielded_5_47": unshielded_5_47,
                    "prime_factorization": facs,
                    "late_prime_divisors_E": late_divs,
                    "space1_bit_exact_parity": space1_parity_exact,
                    "full_Sc_counts": {
                        "S_c": cpp_raw["S_c"],
                        "S_c_lean": cpp_raw["S_c_lean"],
                        "L_cd": cpp_raw["L_cd"],
                        "U_cd": cpp_raw["U_cd"],
                        "P2_P2": cpp_raw["P2_P2"],
                        "W_PAPA": cpp_raw["W_PAPA"],
                        "W_chi_plus": cpp_raw["W_chi_plus"],
                        "W_chi_minus": cpp_raw["W_chi_minus"],
                        "R_L_raw": cpp_raw["R_L_raw"],
                        "L_raw": cpp_raw["L_raw"],
                        "R_U_raw": cpp_raw["R_U_raw"],
                        "U_raw": cpp_raw["U_raw"],
                        "conservation_exact": full_cons_ok,
                    },
                    "p2p2_and_guard_gb01": {
                        "disk_law_100pct": cpp_raw["disk_ok"] == cpp_raw["P2_P2"],
                        "amgm_law_100pct": cpp_raw["amgm_ok"] == cpp_raw["P2_P2"],
                        "L_z2_zero": cpp_raw["L_z2"] == 0,
                        "p2p2_z2_lo_zero": cpp_raw["p2p2_z2_lo"] == 0,
                        "diag_q1_eq_q2_hits": cpp_raw["diag_q1_eq_q2"],
                        "diag_all_dvd_E": cpp_raw["diag_q1_eq_q2"] == cpp_raw["diag_q1_dvd_E"],
                        "coprime_q1_ne_q2_hits": cpp_raw["coprime_q1_ne_q2"],
                        "cross_u1_eq_q2": cpp_raw["cross_u1_eq_q2"],
                        "cross_q1_eq_u2": cpp_raw["cross_q1_eq_u2"],
                        "cross_u1_eq_u2": cpp_raw["cross_u1_eq_u2"],
                        "z1_z1_hits": cpp_raw["z1_z1"],
                        "z1_z2_hits": cpp_raw["z1_z2"],
                        "clamped_rho_eff_audit": clamped_guard,
                    },
                    "extremis_sliver": {
                        "omc_6_cardinality_tuple": {
                            "W_win_ext": cpp_raw["W_win_ext"],
                            "P_low_ext": cpp_raw["P_low_ext"],
                            "P_up_ext": cpp_raw["P_up_ext"],
                            "A_miss_ext": cpp_raw["A_miss_ext"],
                            "CC_ext": cpp_raw["CC_ext"],
                            "W_ext": cpp_raw["W_ext"],
                            "conservation_exact": ext_omc6_ok,
                        },
                        "S_c_ext": cpp_raw["S_c_ext"],
                        "S_c_ext_lean": cpp_raw["S_c_ext_lean"],
                        "S_c_ext_head_primes": cpp_raw["S_c_ext_head_primes"],
                        "L_cd_ext": cpp_raw["L_cd_ext"],
                        "U_cd_ext": cpp_raw["U_cd_ext"],
                        "U_cd_ext_lean": cpp_raw["U_cd_ext_lean"],
                        "W_ext": cpp_raw["W_ext"],
                        "W_ext_lean": cpp_raw["W_ext_lean"],
                        "gpf_dbl_ext": cpp_raw["gpf_dbl_ext"],
                        "chiral_chi4_uncollapsed": {
                            "S_c_ext_plus": cpp_raw["S_c_ext_plus"],
                            "S_c_ext_minus": cpp_raw["S_c_ext_minus"],
                            "U_cd_ext_plus": cpp_raw["U_cd_ext_plus"],
                            "U_cd_ext_minus": cpp_raw["U_cd_ext_minus"],
                            "W_ext_plus": cpp_raw["W_ext_plus"],
                            "W_ext_minus": cpp_raw["W_ext_minus"],
                            "W_ext_chiral_diff": cpp_raw["W_ext_plus"] - cpp_raw["W_ext_minus"],
                            "chiral_conservation_exact": ext_chiral_ok,
                        },
                        "R_U_ext": cpp_raw["R_U_ext"],
                        "U_raw_ext": cpp_raw["U_raw_ext"],
                        "lambda_U_ext": round(float(lam_U_ext_q), 6),
                        "kappa_U_ext": round(float(kappa_U_ext_q), 6),
                        "kappa_U_ext_lean": round(float(kappa_U_ext_lean_q), 6),
                        "kappa_crit_ext": round(float(kappa_crit_ext_q), 6),
                        "margin_ext": round(float(margin_ext_q), 6),
                        "R_U_ext_rail": cpp_raw["R_U_ext_rail"],
                        "U_raw_ext_rail": cpp_raw["U_raw_ext_rail"],
                        "lambda_U_ext_rail": round(float(lam_U_ext_rail_q), 6),
                        "kappa_U_ext_rail": round(float(kappa_U_ext_rail_q), 6),
                        "kappa_crit_ext_rail": round(float(kappa_crit_ext_rail_q), 6),
                        "margin_ext_rail": round(float(margin_ext_rail_q), 6),
                        "rail_eq_uncond_on_3dvdE": rail_eq_uncond_on_3dvdE,
                    },
                    "gram169_weighted_cs": gram169,
                    "signed_omc_telescope_extremis": telescope,
                    "ablation_point": ablation_pt,
                    "target_all_checks_ok": target_ok,
                }
            )

        pre_saw = next(r for r in point_reports if r["label"] == "sawtooth_463cube_minus_11")
        post_saw = next(r for r in point_reports if r["label"] == "sawtooth_463cube_plus_1")
        sawtooth_463_bracket = {
            "cube_boundary": 463**3,
            "pre_E": pre_saw["E"],
            "post_E": post_saw["E"],
            "C_3_jump": [pre_saw["C_3"], post_saw["C_3"]],
            "p_0_jump": [pre_saw["p_0"], post_saw["p_0"]],
            "p_0_sq_jump": [pre_saw["p_0_sq"], post_saw["p_0_sq"]],
            "delta_p_0_sq": post_saw["p_0_sq"] - pre_saw["p_0_sq"],
            "lambda_sum_drop": round(
                pre_saw["p2p2_and_guard_gb01"]["clamped_rho_eff_audit"]["lambda_sum"]
                - post_saw["p2p2_and_guard_gb01"]["clamped_rho_eff_audit"]["lambda_sum"],
                6,
            ),
            "lambda_U_ext_jump": [
                pre_saw["extremis_sliver"]["lambda_U_ext"],
                post_saw["extremis_sliver"]["lambda_U_ext"],
            ],
            "kappa_U_ext_jump": [
                pre_saw["extremis_sliver"]["kappa_U_ext"],
                post_saw["extremis_sliver"]["kappa_U_ext"],
            ],
            "kappa_U_ext_rail_jump": [
                pre_saw["extremis_sliver"]["kappa_U_ext_rail"],
                post_saw["extremis_sliver"]["kappa_U_ext_rail"],
            ],
            "post_late_divisor_523_diag_hits": post_saw["p2p2_and_guard_gb01"]["diag_q1_eq_q2_hits"],
            "pre_unshielded_diag_hits_zero": (pre_saw["p2p2_and_guard_gb01"]["diag_q1_eq_q2_hits"] == 0),
        }

        # 3. Consecutive +2 Scope Audit at 10M (`R40A-GUARD-W1-04`)
        consec_plus2_evens = list(range(9_999_972, 9_999_996, 2))
        ext_primes_10m = space.primes_in_range(7, 223 * 223 - 1)
        min_ow = space.min_owner
        plus2_rows: List[Dict[str, Any]] = []
        plus2_pairs_ok = True
        max_simul_cap_plus2 = 0.0
        for E in consec_plus2_evens:
            arr, r12, _ = goldbach_three_mur_rail_class(E)
            op_counts["three_mur_rail_class_calls"] += 1
            e_mod6 = E % 6
            Sc_e = Uc_e = W_e = Wp_e = Wm_e = 0
            for x in ext_primes_10m:
                ow = min_ow(E - x)
                if ow <= 215:
                    continue
                Sc_e += 1
                if ow == E - x:
                    W_e += 1
                    if (x & 3) == 1:
                        Wp_e += 1
                    else:
                        Wm_e += 1
                else:
                    Uc_e += 1
            RU_e = Uraw_e = RU_er = Uraw_er = 0
            for y in range(E - 223 * 223 + 2, E - 6, 2):
                ow = min_ow(y)
                if ow > 215:
                    RU_e += 1
                    if ow < y:
                        Uraw_e += 1
                    if admissible_mod6_py(y, e_mod6):
                        RU_er += 1
                        if ow < y:
                            Uraw_er += 1
            lam_e = Uraw_e / float(RU_e)
            lam_er = Uraw_er / float(RU_er)
            kap_e = (Uc_e / float(Sc_e)) / lam_e
            kap_er = (Uc_e / float(Sc_e)) / lam_er
            plus2_rows.append(
                {
                    "E": E,
                    "rail": f"E_R{r12}",
                    "arrangement": arr,
                    "S_c_ext": Sc_e,
                    "U_cd_ext": Uc_e,
                    "W_ext": W_e,
                    "W_ext_plus": Wp_e,
                    "W_ext_minus": Wm_e,
                    "kappa_U_ext": round(kap_e, 6),
                    "kappa_U_ext_rail": round(kap_er, 6),
                }
            )
            op_counts["consecutive_plus2_r40a_checks"] += 1

        plus2_pair_audits: List[Dict[str, Any]] = []
        for idx_e in range(len(consec_plus2_evens) - 1):
            E_a = consec_plus2_evens[idx_e]
            E_b = consec_plus2_evens[idx_e + 1]
            shared_odd_div_count = 0
            shared_sc_count = 0
            both_comp_on_shared_sc = 0
            both_comp_on_plow = 0
            for x in ext_primes_10m:
                ya, yb = E_a - x, E_b - x
                if exact_common_divisor(ya, yb) != 1:
                    shared_odd_div_count += 1
                owa, owb = min_ow(ya), min_ow(yb)
                if owa < ya and owb < yb:
                    both_comp_on_plow += 1
                if owa > 215 and owb > 215:
                    shared_sc_count += 1
                    if owa < ya and owb < yb:
                        both_comp_on_shared_sc += 1
            simul_comp_frac_sc = (
                both_comp_on_shared_sc / float(shared_sc_count) if shared_sc_count > 0 else 0.0
            )
            if simul_comp_frac_sc > max_simul_cap_plus2:
                max_simul_cap_plus2 = simul_comp_frac_sc
            rail_flipped = (E_a % 3) != (E_b % 3)
            pair_ok = (shared_odd_div_count == 0) and rail_flipped and (simul_comp_frac_sc < 0.50)
            if not pair_ok:
                plus2_pairs_ok = False
            plus2_pair_audits.append(
                {
                    "E_a": E_a,
                    "E_b": E_b,
                    "rail_transition": f"E_R{E_a % 12}->E_R{E_b % 12}",
                    "mod3_rail_flipped": rail_flipped,
                    "shared_odd_divisors_on_ext": shared_odd_div_count,
                    "shared_S_c_ext_count": shared_sc_count,
                    "both_upper_composite_frac_on_shared_S_c_ext": round(simul_comp_frac_sc, 6),
                    "both_upper_composite_frac_on_P_low_ext": round(
                        both_comp_on_plow / float(len(ext_primes_10m)), 6
                    ),
                }
            )

        # 4. Consecutive K = 35 & K = 385 J1 +12 Chains at 10M (All 6 Rails) + 100M Control
        horizons_10m = [1, 5, 10, 25, 35, 70, 105, 175, 215, 385]
        chains_10m: List[Dict[str, Any]] = []
        chains_10m_all_ok = True
        chain_parity_all_exact = True

        for _, E0 in ten_m_hard_bases:
            C3 = icbrt_exact(E0)
            p0 = next_prime_from_bank(C3, prime_bank_10k)
            op_counts["icbrt_exact_calls"] += 1
            c_raw = run_cpp_chain(cpp_bin, cpp_bank, E0, C3, p0, 385)
            op_counts["cpp_prime_bank_chain_evals"] += 1

            sp_steps = evaluate_chain_via_space1(space, E0, C3, p0, 385)
            cpp_steps_tuples = [tuple(r) for r in c_raw["steps"]]
            ch_parity_ok = (cpp_steps_tuples == sp_steps)
            if ch_parity_ok:
                op_counts["space1_bit_exact_chain_parities"] += 1
            else:
                chain_parity_all_exact = False
                chains_10m_all_ok = False

            summary = summarize_chain_horizons(c_raw, horizons_10m, op_counts)
            summary["space1_bit_exact_385_parity"] = ch_parity_ok
            cb = summary["coblock_audit"]
            cb_ok = (
                cb["coblocks_K35_all"] == 0
                and cb["coblocks_Kc3_all"] == 0
                and cb["coblocks_Kmax_q_gt_Kmax"] == 0
                and cb["coblocks_Kmax_q_in_C3_to_Kmax"] == cb["coblocks_Kmax_lag_div_q_exact"]
            )
            summary["coblock_sharpness_gate_ok"] = cb_ok
            if not (
                summary["all_conservation_ok"]
                and summary["all_chiral_conservation_ok"]
                and summary["all_const_p0_ok"]
                and summary["all_bdry_ext_zero_ok"]
                and cb_ok
                and all(
                    v["envelope_strictly_below_crit"]
                    and v["l2_linf_dominates_delta_max"]
                    and v["l2_linf_rail_dominates_delta_max"]
                    for v in summary["by_K"].values()
                )
            ):
                chains_10m_all_ok = False
            chains_10m.append(summary)

        # 100M K = 35 & K = 385 J1 +12 control at E0 = 99,999,990 (C_3 = 464 > 385)
        E0_100m = 99_999_990
        C3_100m = icbrt_exact(E0_100m)
        p0_100m = next_prime_from_bank(C3_100m, prime_bank_10k)
        c_raw_100m = run_cpp_chain(cpp_bin, cpp_bank, E0_100m, C3_100m, p0_100m, 385)
        op_counts["cpp_prime_bank_chain_evals"] += 1
        chain_100m = summarize_chain_horizons(
            c_raw_100m, [1, 5, 10, 25, 35, 105, 385], op_counts
        )
        cb_100m = chain_100m["coblock_audit"]
        chain_100m_ok = (
            chain_100m["all_conservation_ok"]
            and chain_100m["all_chiral_conservation_ok"]
            and chain_100m["all_const_p0_ok"]
            and chain_100m["all_bdry_ext_zero_ok"]
            and cb_100m["coblocks_K35_all"] == 0
            and cb_100m["coblocks_Kc3_all"] == 0
            and cb_100m["coblocks_Kmax_q_in_C3_to_Kmax"] == 0
            and cb_100m["coblocks_Kmax_q_gt_Kmax"] == 0
            and all(
                v["envelope_strictly_below_crit"]
                and v["l2_linf_dominates_delta_max"]
                and v["l2_linf_rail_dominates_delta_max"]
                for v in chain_100m["by_K"].values()
            )
        )
        chain_100m["coblock_zero_all_K385_ok"] = chain_100m_ok

        sp_ops = space.op_counts
        op_counts["space1_cardinal_reads"] = sp_ops["space1_cardinal_reads"]
        op_counts["space1_prime_bank_reads"] = sp_ops["space1_prime_bank_reads"]

    # 5. Aggregate Summaries
    all_pts = point_reports
    orig_15 = [r for r in all_pts if r["suite"] != "adversarial_gpf_dbl_stress"]
    adv_2 = [r for r in all_pts if r["suite"] == "adversarial_gpf_dbl_stress"]

    ext_covers = [r["ablation_point"]["eft_on_extremis_cover"] for r in all_pts]
    c3_unions = [r["ablation_point"]["eft_on_c3_union_cover"] for r in all_pts]
    p2p2_nets = [r["ablation_point"]["eft_on_p2p2_net_cover"] for r in all_pts]
    off_unscreened = [r["ablation_point"]["eft_off_unscreened_5_sqE"] for r in all_pts]
    off_crude = [r["ablation_point"]["eft_off_crude_unsplit"] for r in all_pts]

    e169_vals = [r["gram169_weighted_cs"]["E169_w_float"] for r in all_pts]
    cs_ubs = [r["gram169_weighted_cs"]["cs_cover_ub_float"] for r in all_pts]
    unscr_169_ubs = [r["gram169_weighted_cs"]["eft_off_169_ablation"]["unscreened_5_sqE_cs_cover_ub"] for r in all_pts]
    ls_caps = [r["gram169_weighted_cs"]["eft_off_169_ablation"]["large_sieve_cap_float"] for r in all_pts]
    ls_ubs = [r["gram169_weighted_cs"]["eft_off_169_ablation"]["large_sieve_cs_cover_ub"] for r in all_pts]

    eft_on_vs_off_ablation = {
        "total_point_targets": len(all_pts),
        "pass1_targets_count": len(orig_15),
        "adversarial_gpf_dbl_targets_count": len(adv_2),
        "eft_on_extremis_pass_count": sum(1 for r in all_pts if r["ablation_point"]["eft_on_extremis_pass"]),
        "eft_on_extremis_pass_rate": 1.0 if all(r["ablation_point"]["eft_on_extremis_pass"] for r in all_pts) else 0.0,
        "eft_on_extremis_cover_range": [min(ext_covers), max(ext_covers)],
        "eft_on_c3_union_pass_count": sum(1 for r in all_pts if r["ablation_point"]["eft_on_c3_union_pass"]),
        "eft_on_c3_union_range": [min(c3_unions), max(c3_unions)],
        "eft_on_p2p2_net_pass_count": sum(1 for r in all_pts if r["ablation_point"]["eft_on_p2p2_net_pass"]),
        "eft_on_p2p2_net_range": [min(p2p2_nets), max(p2p2_nets)],
        "eft_off_unscreened_5_sqE_pass_count": sum(1 for r in all_pts if r["ablation_point"]["eft_off_unscreened_pass"]),
        "eft_off_unscreened_5_sqE_range": [min(off_unscreened), max(off_unscreened)],
        "eft_off_crude_unsplit_pass_count": sum(1 for r in all_pts if r["ablation_point"]["eft_off_crude_unsplit_pass"]),
        "eft_off_crude_unsplit_range": [min(off_crude), max(off_crude)],
        # Paired #169 Weighted-Gram Cauchy-Schwarz Kill-Switch (T2-P2-1)
        "eft_on_gram169_pure_Q_pass_count": sum(1 for r in all_pts if r["gram169_weighted_cs"]["pure_Q_sqfree_cs_certified"]),
        "eft_on_gram169_E169_w_range": [min(e169_vals), max(e169_vals)],
        "eft_on_gram169_cs_cover_ub_range": [min(cs_ubs), max(cs_ubs)],
        "eft_off_gram169_unscreened_5_sqE_pass_count": sum(
            1 for r in all_pts if r["gram169_weighted_cs"]["eft_off_169_ablation"]["unscreened_5_sqE_precond_H_lt_1"]
        ),
        "eft_off_gram169_unscreened_5_sqE_cs_ub_range": [min(unscr_169_ubs), max(unscr_169_ubs)],
        "eft_off_gram169_large_sieve_pass_count": sum(
            1 for r in all_pts if r["gram169_weighted_cs"]["eft_off_169_ablation"]["large_sieve_pure_Q_certified"]
        ),
        "eft_off_gram169_large_sieve_cap_range": [min(ls_caps), max(ls_caps)],
        "eft_off_gram169_large_sieve_cs_ub_range": [min(ls_ubs), max(ls_ubs)],
        "eft_on_beats_all_eft_off": (
            all(r["ablation_point"]["eft_on_beats_both_off"] for r in all_pts)
            and all(r["gram169_weighted_cs"]["eft_off_169_ablation"]["eft_on_beats_both_169_off"] for r in all_pts)
        ),
    }

    # T2-P2-1 summary
    t2_p2_1_summary = {
        "total_targets_verified": len(all_pts),
        "all_g00_identities_exact": all(r["gram169_weighted_cs"]["g00_all_exact"] for r in all_pts),
        "total_late_primes_g00_checked": sum(
            r["gram169_weighted_cs"]["g00_nondiv_exact_count"] + r["gram169_weighted_cs"]["g00_div_exact_count"]
            for r in all_pts
        ),
        "all_U_cd_plus_gpf_dbl_eq_sum_NR_exact": all(
            r["gram169_weighted_cs"]["U_cd_ext_plus_gpf_dbl_eq_sum_NR_exact"] for r in all_pts
        ),
        "all_pure_Q_sqfree_cs_certified": all(
            r["gram169_weighted_cs"]["pure_Q_sqfree_cs_certified"] for r in all_pts
        ),
        "all_E169_w_below_087177": all(
            r["gram169_weighted_cs"]["E169_w_below_asymp_087177"] for r in all_pts
        ),
        "asymp_E169_crit": round(ASYMP_E169_CRIT, 6),
        "E169_w_range_all_17": [min(e169_vals), max(e169_vals)],
        "cs_cover_ub_range_all_17": [min(cs_ubs), max(cs_ubs)],
        "non_adversarial_gpf_dbl_max": max(r["gram169_weighted_cs"]["gpf_dbl_ext"] for r in orig_15),
        "adversarial_gpf_dbl_stress_tests": [
            {
                "label": r["label"],
                "E": r["E"],
                "rail": r["rail"],
                "C_3": r["C_3"],
                "p_0": r["p_0"],
                "S_c_ext": r["extremis_sliver"]["S_c_ext"],
                "U_cd_ext": r["extremis_sliver"]["U_cd_ext"],
                "W_ext": r["extremis_sliver"]["W_ext"],
                "gpf_dbl_ext": r["gram169_weighted_cs"]["gpf_dbl_ext"],
                "sum_N_R_ext_all_late": r["gram169_weighted_cs"]["sum_N_R_ext_all_late"],
                "U_cd_plus_gpf_dbl_eq_sum_NR_exact": r["gram169_weighted_cs"]["U_cd_ext_plus_gpf_dbl_eq_sum_NR_exact"],
                "E169_w_float": r["gram169_weighted_cs"]["E169_w_float"],
                "cs_cover_ub_float": r["gram169_weighted_cs"]["cs_cover_ub_float"],
                "pure_Q_sqfree_cs_certified": r["gram169_weighted_cs"]["pure_Q_sqfree_cs_certified"],
                "space1_bit_exact_parity": r["space1_bit_exact_parity"],
            }
            for r in adv_2
        ],
    }

    # T2-P2-2 telescope & Lambert sign-split summary across the 15 T2 point targets (and all 17)
    cond_ratios_15 = [r["signed_omc_telescope_extremis"]["prime_conditioned_1_over_pm1"]["D_over_A_cond"] for r in orig_15]
    tail_ratios_15 = [r["signed_omc_telescope_extremis"]["post_c3_tail"]["D_over_A_tail"] for r in orig_15]
    t2_p2_2_telescope_summary = {
        "lambert_alpha_tel_star": round(ALPHA_TEL_STAR, 6),
        "cond_asymp_limit_1_minus_expGamma_over_2": round(COND_TELESCOPE_ASYMP_LIMIT, 6),
        "tail_asymp_limit_1_minus_3_over_2_1plusln2": round(TAIL_TELESCOPE_ASYMP_LIMIT, 6),
        "all_17_targets_all_5_telescopes_exact_Q": all(
            r["signed_omc_telescope_extremis"]["all_5_exact_Q_identities_ok"] for r in all_pts
        ),
        "orig_15_D_over_A_cond_range": [min(cond_ratios_15), max(cond_ratios_15)],
        "orig_15_D_over_A_tail_range": [min(tail_ratios_15), max(tail_ratios_15)],
        "orig_15_cond_sign_counts": {
            "cube_neg_helps": sum(1 for r in orig_15 if r["signed_omc_telescope_extremis"]["prime_conditioned_1_over_pm1"]["cube_helps_neg"]),
            "mid_lo_neg_helps": sum(1 for r in orig_15 if r["signed_omc_telescope_extremis"]["prime_conditioned_1_over_pm1"]["mid_lo_helps_neg"]),
            "mid_hi_pos_adverse": sum(1 for r in orig_15 if r["signed_omc_telescope_extremis"]["prime_conditioned_1_over_pm1"]["mid_hi_adverse_pos"]),
            "z2_pos_adverse": sum(1 for r in orig_15 if r["signed_omc_telescope_extremis"]["prime_conditioned_1_over_pm1"]["z2_adverse_pos"]),
        },
        "orig_15_post_c3_tail_sign_counts": {
            "mid_lo_neg_helps": sum(1 for r in orig_15 if r["signed_omc_telescope_extremis"]["post_c3_tail"]["mid_lo_helps_neg"]),
            "mid_hi_pos_adverse": sum(1 for r in orig_15 if r["signed_omc_telescope_extremis"]["post_c3_tail"]["mid_hi_adverse_pos"]),
            "z2_pos_adverse": sum(1 for r in orig_15 if r["signed_omc_telescope_extremis"]["post_c3_tail"]["z2_adverse_pos"]),
        },
        "hm1_late_divisor_fix_parity_check": {
            "E999954_z2_fixed": next(
                r["signed_omc_telescope_extremis"]["extremis_single_arm_tail_nu"]["zone2_upper_tail_float"]
                for r in orig_15 if r["E"] == 999_954
            ),
            "E999996_mid_semiprime_fixed": next(
                r["signed_omc_telescope_extremis"]["extremis_single_arm_tail_nu"]["mid_semiprime_float"]
                for r in orig_15 if r["E"] == 999_996
            ),
            "E999954_matches_B2_14_037292": abs(
                next(
                    r["signed_omc_telescope_extremis"]["extremis_single_arm_tail_nu"]["zone2_upper_tail_float"]
                    for r in orig_15 if r["E"] == 999_954
                ) - 14.037292
            ) < 1e-6,
            "E999996_matches_B2_26_262997": abs(
                next(
                    r["signed_omc_telescope_extremis"]["extremis_single_arm_tail_nu"]["mid_semiprime_float"]
                    for r in orig_15 if r["E"] == 999_996
                ) - 26.262997
            ) < 1e-6,
        },
    }

    # Aggregate 10M 6-rail chain statistics for K=1, K=35, K=215, K=385 (BOTH unconditioned & active-Mod-6-rail + L^2->L^inf)
    chain_10m_agg: Dict[str, Any] = {}
    for K_key in ("1", "35", "215", "385"):
        entries = [c["by_K"][K_key] for c in chains_10m]
        chain_10m_agg[f"K_{K_key}"] = {
            "rails_count": len(entries),
            "mean_K_range": [min(e["mean_K_unw"] for e in entries), max(e["mean_K_unw"] for e in entries)],
            "fubini_K_range": [min(e["kappa_fubini"] for e in entries), max(e["kappa_fubini"] for e in entries)],
            "max_abs_err_mean_from_1": max(e["abs_err_mean_from_1"] for e in entries),
            "max_abs_err_fubini_from_1": max(e["abs_err_fubini_from_1"] for e in entries),
            "pointwise_worst_kappa_across_all_rails": max(e["pointwise_worst_kappa_K"] for e in entries),
            "pointwise_min_kappa_across_all_rails": min(e["pointwise_min_kappa_K"] for e in entries),
            "max_delta_max_K": max(e["delta_max_K"] for e in entries),
            "max_Var_K": max(e["Var_K"] for e in entries),
            "max_sqrt_K_Var_K_l2_linf": max(e["sqrt_K_Var_K_l2_linf"] for e in entries),
            "max_step_jump_K": max(e["max_step_jump_K"] for e in entries),
            "max_pointwise_envelope_K": max(e["pointwise_envelope_K"] for e in entries),
            "min_kappa_crit_ext_K": min(e["min_kappa_crit_ext_K"] for e in entries),
            "min_worst_case_margin_K": min(e["worst_case_margin_K"] for e in entries),
            # Active-Mod-6-rail reconciliation
            "mean_K_rail_range": [min(e["mean_K_rail"] for e in entries), max(e["mean_K_rail"] for e in entries)],
            "fubini_K_rail_range": [min(e["kappa_fubini_rail"] for e in entries), max(e["kappa_fubini_rail"] for e in entries)],
            "max_abs_err_mean_rail_from_1": max(e["abs_err_mean_rail_from_1"] for e in entries),
            "max_abs_err_fubini_rail_from_1": max(e["abs_err_fubini_rail_from_1"] for e in entries),
            "pointwise_worst_kappa_rail_across_all_rails": max(e["pointwise_worst_kappa_rail_K"] for e in entries),
            "max_delta_max_rail_K": max(e["delta_max_rail_K"] for e in entries),
            "max_Var_K_rail": max(e["Var_K_rail"] for e in entries),
            "max_sqrt_K_Var_K_rail_l2_linf": max(e["sqrt_K_Var_K_rail_l2_linf"] for e in entries),
            "min_kappa_crit_ext_rail_K": min(e["min_kappa_crit_ext_rail_K"] for e in entries),
            "all_rails_l2_linf_clears_headroom": all(e["l2_linf_rail_clears_headroom"] for e in entries),
            "min_W_ext_K": min(e["min_W_ext_K"] for e in entries),
        }

    rho_gt1_targets = [
        r["label"] for r in all_pts if r["p2p2_and_guard_gb01"]["clamped_rho_eff_audit"]["rho_gt_1_clamped"]
    ]
    unclamped_overshoot_targets = [
        r["label"]
        for r in all_pts
        if r["p2p2_and_guard_gb01"]["clamped_rho_eff_audit"]["unclamped_overshoots_edge"]
    ]
    diag_divisor_targets = [
        {
            "label": r["label"],
            "E": r["E"],
            "late_prime_divisors_E": r["late_prime_divisors_E"],
            "diag_q1_eq_q2_hits": r["p2p2_and_guard_gb01"]["diag_q1_eq_q2_hits"],
            "diag_all_dvd_E": r["p2p2_and_guard_gb01"]["diag_all_dvd_E"],
        }
        for r in all_pts
        if r["p2p2_and_guard_gb01"]["diag_q1_eq_q2_hits"] > 0
    ]

    v327_guard_gb01_ok = (
        len(rho_gt1_targets) >= 3
        and len(unclamped_overshoot_targets) >= 2
        and all(r["p2p2_and_guard_gb01"]["clamped_rho_eff_audit"]["clamped_box_monotone_ok"] for r in all_pts)
        and all(r["p2p2_and_guard_gb01"]["diag_all_dvd_E"] for r in all_pts)
        and any(d["label"] == "shielded_100M_99999990" and d["diag_q1_eq_q2_hits"] > 0 for d in diag_divisor_targets)
        and any(d["label"] == "sawtooth_463cube_plus_1" and d["diag_q1_eq_q2_hits"] > 0 for d in diag_divisor_targets)
    )

    r40a_guard_w1_04_ok = (
        plus2_pairs_ok
        and max_simul_cap_plus2 < 0.50
        and chain_10m_agg["K_385"]["max_abs_err_mean_rail_from_1"] < chain_10m_agg["K_385"]["max_delta_max_rail_K"]
        and chain_10m_agg["K_385"]["pointwise_worst_kappa_rail_across_all_rails"]
        > chain_10m_agg["K_385"]["mean_K_rail_range"][1]
    )

    t2_p2_1_ok = (
        t2_p2_1_summary["all_g00_identities_exact"]
        and t2_p2_1_summary["all_U_cd_plus_gpf_dbl_eq_sum_NR_exact"]
        and t2_p2_1_summary["all_pure_Q_sqfree_cs_certified"]
        and t2_p2_1_summary["all_E169_w_below_087177"]
        and all(a["gpf_dbl_ext"] >= 1 for a in t2_p2_1_summary["adversarial_gpf_dbl_stress_tests"])
    )

    t2_p2_2_ok = (
        t2_p2_2_telescope_summary["all_17_targets_all_5_telescopes_exact_Q"]
        and t2_p2_2_telescope_summary["hm1_late_divisor_fix_parity_check"]["E999954_matches_B2_14_037292"]
        and t2_p2_2_telescope_summary["hm1_late_divisor_fix_parity_check"]["E999996_matches_B2_26_262997"]
        and chain_10m_agg["K_385"]["all_rails_l2_linf_clears_headroom"]
        and chain_100m["by_K"]["385"]["l2_linf_rail_clears_headroom"]
        and (chain_10m_agg["K_385"]["max_abs_err_mean_rail_from_1"] < chain_10m_agg["K_385"]["max_abs_err_mean_from_1"])
    )

    all_checks_ok = (
        all_point_checks_ok
        and parity_all_exact
        and chains_10m_all_ok
        and chain_parity_all_exact
        and chain_100m_ok
        and v327_guard_gb01_ok
        and r40a_guard_w1_04_ok
        and t2_p2_1_ok
        and t2_p2_2_ok
        and eft_on_vs_off_ablation["eft_on_beats_all_eft_off"]
    )

    receipt: Dict[str, Any] = {
        "worker": "Tachikoma T2",
        "track": "Track B Multi-Bias Verification",
        "version": "v3.29-research",
        "pass": "pass2",
        "conjecture": "Goldbach",
        "target_seam": "GB-SEAM-KAPPA",
        "all_checks_ok": all_checks_ok,
        "native_operator_receipts": op_counts,
        "eft_on_vs_off_ablation": eft_on_vs_off_ablation,
        "verification_gates": {
            "all_17_point_targets_ok": all_point_checks_ok,
            "space1_vs_cpp_bit_exact_point_parity": parity_all_exact,
            "space1_vs_cpp_point_parity_count": parity_checks_count,
            "t2_p2_1_gram169_exact_Q_and_gpf_dbl_stress_ok": t2_p2_1_ok,
            "t2_p2_2_telescope_rail_and_l2_linf_ok": t2_p2_2_ok,
            "signed_omc_all_5_telescopes_exact_Q_all_17": t2_p2_2_telescope_summary["all_17_targets_all_5_telescopes_exact_Q"],
            "extremis_L_cd_zero_all_17_points_and_2695_chain_evens": (
                all(r["extremis_sliver"]["L_cd_ext"] == 0 for r in all_pts)
                and chains_10m_all_ok
                and chain_100m_ok
            ),
            "chiral_chi4_uncollapsed_conservation_all_ok": (
                all(r["extremis_sliver"]["chiral_chi4_uncollapsed"]["chiral_conservation_exact"] for r in all_pts)
                and all(c["all_chiral_conservation_ok"] for c in chains_10m)
                and chain_100m["all_chiral_conservation_ok"]
            ),
            "v327_guard_gb01_clamped_rho_eff_and_diag_split_ok": v327_guard_gb01_ok,
            "r40a_guard_w1_04_chain_vs_pointwise_and_plus2_ok": r40a_guard_w1_04_ok,
            "chains_10m_6rails_K385_all_ok": chains_10m_all_ok,
            "chains_10m_space1_bit_exact_2310_evens_parity": chain_parity_all_exact,
            "chain_100m_99999990_K385_zero_coblocks_ok": chain_100m_ok,
        },
        "t2_p2_1_gram169_summary": t2_p2_1_summary,
        "t2_p2_2_telescope_and_rail_summary": t2_p2_2_telescope_summary,
        "v327_guard_gb01_summary": {
            "rho_gt_1_clamped_targets": rho_gt1_targets,
            "unclamped_edge_overshoot_targets_caught": unclamped_overshoot_targets,
            "diagonal_late_divisor_split_targets": diag_divisor_targets,
            "zero_diag_hits_on_all_unshielded_targets": all(
                r["p2p2_and_guard_gb01"]["diag_q1_eq_q2_hits"] == 0
                for r in all_pts
                if len(r["late_prime_divisors_E"]) == 0
            ),
        },
        "r40a_guard_w1_04_summary": {
            "honest_separation_finding": (
                "Active-Mod-6-rail conditioning tightens 10M K=385 |mean_385 - 1| sharply, while "
                "delta_max(K) and L^2->L^inf sqrt(K*Var_K) quantify the honest pointwise separation "
                "between chain averaging and isolated K=1 closure."
            ),
            "consecutive_plus2_10M_block": {
                "evens": consec_plus2_evens,
                "all_adjacent_pairs_zero_shared_odd_divisors": plus2_pairs_ok,
                "max_simultaneous_composite_frac_on_shared_S_c_ext": round(max_simul_cap_plus2, 6),
                "rows": plus2_rows,
                "adjacent_pair_audits": plus2_pair_audits,
            },
        },
        "sawtooth_463_cube_bracket": sawtooth_463_bracket,
        "chains_10M_6rails_aggregate": chain_10m_agg,
        "chains_10M_6rails": chains_10m,
        "chain_100M_99999990_K385_control": chain_100m,
        "point_targets": point_reports,
    }

    LAB_DIR.mkdir(parents=True, exist_ok=True)
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(f"Tachikoma T2 Pass 2 | all_checks_ok={all_checks_ok}")
    print(f"  Point targets: {len(all_pts)} (15 Pass-1 + 2 adv gpf_dbl>=1; Space #1 bit-exact parity: {parity_checks_count}/{parity_checks_count})")
    print(f"  T2-P2-1 #169 pure-Q CS certified: {eft_on_vs_off_ablation['eft_on_gram169_pure_Q_pass_count']}/{len(all_pts)}, E169_w={t2_p2_1_summary['E169_w_range_all_17']}, CS_UB={t2_p2_1_summary['cs_cover_ub_range_all_17']}")
    print(f"  T2-P2-1 adv gpf_dbl>=1: {[(a['label'], a['gpf_dbl_ext'], a['E169_w_float'], a['cs_cover_ub_float']) for a in t2_p2_1_summary['adversarial_gpf_dbl_stress_tests']]}")
    print(f"  T2-P2-1 EFT-OFF #169: unscr={eft_on_vs_off_ablation['eft_off_gram169_unscreened_5_sqE_pass_count']}/{len(all_pts)} ({eft_on_vs_off_ablation['eft_off_gram169_unscreened_5_sqE_cs_ub_range']}), LS={eft_on_vs_off_ablation['eft_off_gram169_large_sieve_pass_count']}/{len(all_pts)} ({eft_on_vs_off_ablation['eft_off_gram169_large_sieve_cap_range']})")
    print(f"  T2-P2-2 Telescopes (15 orig): D_cond/A_cond={t2_p2_2_telescope_summary['orig_15_D_over_A_cond_range']}, D_tail/A_tail={t2_p2_2_telescope_summary['orig_15_D_over_A_tail_range']}, late_fix_parity={t2_p2_2_telescope_summary['hm1_late_divisor_fix_parity_check']}")
    c10_385 = chain_10m_agg["K_385"]
    print(f"  T2-P2-2 10M K=385: |mean-1| uncond={c10_385['max_abs_err_mean_from_1']} -> rail={c10_385['max_abs_err_mean_rail_from_1']}, max sqrt(385*Var_rail)={c10_385['max_sqrt_K_Var_K_rail_l2_linf']}")
    c100_385 = chain_100m["by_K"]["385"]
    print(f"  T2-P2-2 100M K=385: mean_rail={c100_385['mean_K_rail']}, Var_rail={c100_385['Var_K_rail']}, sqrt(385*Var_rail)={c100_385['sqrt_K_Var_K_rail_l2_linf']}")
    return 0 if all_checks_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
