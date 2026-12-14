#!/usr/bin/env python3
"""
Tachikoma T5 (Pass 2) — ExactFlickerTheorem v3.26-research
Twin Primes c >= 3 Multi-Hop #049 Burau & p = 37 -> 41 Exact Tail-Chain Lift
Multi-Bias Shard (Full Ladder p = 7..41; Q1: {19,23,29}; Q2: {31,37}; Q3: 37 -> 41 Frontier).

Pass 2 Upgrades (per Hall Monitor HM2):
1. Full `p = 7..41` (10 primes x 4 theta = 40/40 cells) Two-Tier MGF Ledger with exact
   zero-residual closed-form Tier-1 identity `M_Markov2 - M_indep`, dimensionless ratio
   `R_span < 1`, exponential-tilt algebraic closure check, and zero-cost `pair_hist_A`
   parent adjacent-gap correlation & exponential covariance `2/(p-2)*Cov(e^{lam d_i}, e^{lam d_{i+1}})`.
2. Unified `Mod-5 x Mod-7` (`mod 210`) Multi-Order Arc Extinction Theorem across all 1,225
   Space #1 primes `11 <= p <= 9,973` (`50%` `c=3`, `50%` `(0,0)`, `58.33%` joint `c=4`,
   `75%` Mod-5 / `87.50%` joint `c=5`, 3-prime forbidden frontier `p = 41, 43, 47`) plus
   Mod-5-guided `Z_p`-edge (`d == 0 mod p_B`) & `D_cut = ceil(D_max(p_A)/2) = 44` tail-lift fix
   capturing 100% of all 3,052 `c = 3` chains and exact `J_twin(41) = 90` (`[15,41,14,21]`).
3. Canonical `W_twin_strict = k_hi - k_lo + 1` (`300` at `p = 41`, matching Bridge 4) locked
   alongside `W_twin_floor = 301`. Pure Python 3 stdlib + `eft_kernel_lib` (+ external C++17
   binary strictly outside `.git`). Zero `.lean` edits, zero `.csv`, zero wall-clock timestamps.
"""
from __future__ import annotations

import hashlib
import json
import math
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
PYTHON_ROOT = REPO_ROOT / "Python"
if str(PYTHON_ROOT) not in sys.path:
    sys.path.insert(0, str(PYTHON_ROOT))

from eft_kernel_lib.engines.flicker_engine import FlickerEngine
from eft_kernel_lib.engines.inverse_flicker_wave import (
    b_pulse_z,
    inv_flicker_prime_bank_prod,
    inv_flicker_z,
    w_orth,
)
from eft_kernel_lib.engines.shadow_wave_burau import ShadowWaveBurauEngine
from eft_kernel_lib.ref.space_access import (
    EFTSpace,
    lifted_quotient_shear,
    omc_defect,
    wave_shear_quotient_witness,
)
from eft_kernel_lib.ref.spec_contracts import (
    exact_common_divisor,
    exact_common_multiple,
    mod_inv_prime,
)

LAB_DIR = REPO_ROOT / "research" / "v3_26_ReciprocalHyperbola_LiveWave_LargeN_Lab"
SHARD_DIR = LAB_DIR / "multibias_shards"
RECEIPT_PATH = SHARD_DIR / "receipt_t5_twin_multihop_p41.json"
BRIDGE4_RECEIPT_PATH = LAB_DIR / "receipt_bridge_4_twin_multihop.json"

EXT_BIN_DIR = Path("/home/nothideokuze/NewMagik/EFT_Precomputed_Space/bin")
EXT_BIN_PATH = EXT_BIN_DIR / "t5_twin_multihop_p41"
EXT_BIN_STAMP = EXT_BIN_DIR / "t5_twin_multihop_p41.sha256"

PRIMES_TO_43: Tuple[int, ...] = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)

# ---------------------------------------------------------------------------
# Embedded Self-Contained C++17 2-Stage Joint #163 CRT-Lifted Automaton Source
# Compiled strictly outside `.git` into EXT_BIN_PATH via `g++ -x c++ -`.
# ---------------------------------------------------------------------------
CPP_SOURCE = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <vector>
#include <omp.h>

using u64 = uint64_t;
using u128 = __uint128_t;

static std::string u128_to_str(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + (v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static u64 mod_pow_u64(u64 base, u64 exp, u64 mod) {
    u64 acc = 1 % mod;
    u64 b = base % mod;
    while (exp > 0) {
        if (exp & 1ULL) acc = (u64)((u128)acc * b % mod);
        b = (u64)((u128)b * b % mod);
        exp >>= 1;
    }
    return acc;
}

static u64 mod_inv_prime_u64(u64 a, u64 p) {
    return mod_pow_u64(a % p, p - 2, p);
}

static constexpr int ALL_PRIMES[] = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43};
static constexpr int NUM_ALL_PRIMES = 12;

static int prime_index(int p) {
    for (int i = 0; i < NUM_ALL_PRIMES; ++i) {
        if (ALL_PRIMES[i] == p) return i;
    }
    return -1;
}

static constexpr int MAX_C = 8;
static constexpr int MAX_GA = 96;
static constexpr int MAX_GB = 384;
static constexpr int MAX_MOD_D = 128;
static constexpr int PAD_L = 32;
static constexpr int PAD_R = 128;
static constexpr int CHUNK_SLOTS = 4096;

struct BestWitness {
    int max_step = 0;
    u64 mult = 0;
    u128 min_k_void = ~((u128)0);
    int sub_len = 0;
    int sub_gaps[16] = {0};

    void update(int step, u64 cnt, u128 k_void, const int* sg, int sl) {
        if (step > max_step) {
            max_step = step;
            mult = cnt;
            min_k_void = k_void;
            sub_len = std::min(sl, 16);
            for (int i = 0; i < sub_len; ++i) sub_gaps[i] = sg[i];
        } else if (step == max_step) {
            mult += cnt;
            if (k_void < min_k_void) {
                min_k_void = k_void;
                sub_len = std::min(sl, 16);
                for (int i = 0; i < sub_len; ++i) sub_gaps[i] = sg[i];
            }
        }
    }

    void merge_from(const BestWitness& o) {
        if (o.max_step == 0) return;
        if (o.max_step > max_step) {
            *this = o;
        } else if (o.max_step == max_step) {
            mult += o.mult;
            if (o.min_k_void < min_k_void) {
                min_k_void = o.min_k_void;
                sub_len = o.sub_len;
                for (int i = 0; i < sub_len; ++i) sub_gaps[i] = o.sub_gaps[i];
            }
        }
    }
};

struct TailLiftStats {
    u64 parent_gaps_tagged = 0;
    u64 lifted_copies_total = 0;
    u64 copies_by_cB[MAX_C] = {0};
    int max_cB_seen = 0;
    BestWitness best_overall;
    BestWitness best_by_cB[MAX_C];

    void merge_from(const TailLiftStats& o) {
        parent_gaps_tagged += o.parent_gaps_tagged;
        lifted_copies_total += o.lifted_copies_total;
        for (int c = 0; c < MAX_C; ++c) {
            copies_by_cB[c] += o.copies_by_cB[c];
            best_by_cB[c].merge_from(o.best_by_cB[c]);
        }
        if (o.max_cB_seen > max_cB_seen) max_cB_seen = o.max_cB_seen;
        best_overall.merge_from(o.best_overall);
    }
};

struct alignas(64) StageTables {
    int p = 0;
    int m_p = 0;
    int h1 = 0, h2 = 0;
    int a_p = 0, b_p = 0;
    u64 H_mask = 0;
    u64 open_mask = 0;
    uint8_t add_mod[48][MAX_MOD_D];
    uint8_t sub_mod[48][MAX_MOD_D];
    uint8_t d_mod[256];
    u64 left_ex_d[MAX_MOD_D];
    u64 right_ex_d[MAX_MOD_D];
    u64 right_ex_mod[48];
    uint8_t is_H_step[MAX_MOD_D];
    uint8_t step_class[MAX_MOD_D];
    uint8_t c1_mult_mod[48][48];
    int min_span_thresh[MAX_C];

    void init(int prime) {
        p = prime;
        assert(p < 48);
        m_p = (p + 1) / 6;
        h1 = m_p;
        h2 = p - m_p;
        a_p = 2 * m_p;
        b_p = p - a_p;
        H_mask = (1ULL << h1) | (1ULL << h2);
        open_mask = ((1ULL << p) - 1ULL) & ~H_mask;
        for (int d = 0; d < 256; ++d) d_mod[d] = (uint8_t)(d % p);
        for (int r = 0; r < p; ++r) {
            for (int d = 0; d < MAX_MOD_D; ++d) {
                add_mod[r][d] = (uint8_t)((r + d) % p);
                int s = (r - (d % p)) % p;
                if (s < 0) s += p;
                sub_mod[r][d] = (uint8_t)s;
            }
        }
        u64 left_ex_mod[48] = {0};
        for (int rem = 0; rem < p; ++rem) {
            u64 lm = 0, rm = 0;
            for (int r = 0; r < p; ++r) {
                if (!(open_mask & (1ULL << r))) continue;
                int prev_r = (r - rem + p) % p;
                int next_r = (r + rem) % p;
                if (H_mask & (1ULL << prev_r)) lm |= (1ULL << r);
                if (H_mask & (1ULL << next_r)) rm |= (1ULL << r);
            }
            left_ex_mod[rem] = lm;
            right_ex_mod[rem] = rm;
        }
        for (int d = 0; d < MAX_MOD_D; ++d) {
            int rem = d % p;
            left_ex_d[d] = left_ex_mod[rem];
            right_ex_d[d] = right_ex_mod[rem];
            if (rem == 0) {
                is_H_step[d] = 1;
                step_class[d] = 3;
            } else if (rem == a_p) {
                is_H_step[d] = 1;
                step_class[d] = 1;
            } else if (rem == b_p) {
                is_H_step[d] = 1;
                step_class[d] = 2;
            } else {
                is_H_step[d] = 0;
                step_class[d] = 0;
            }
        }
        for (int r0 = 0; r0 < p; ++r0) {
            for (int r1 = 0; r1 < p; ++r1) {
                int cnt = 0;
                int hs[2] = {h1, h2};
                for (int hi = 0; hi < 2; ++hi) {
                    int s = hs[hi];
                    int rl = (s - r0 + p) % p;
                    int rr = (s + r1) % p;
                    if (!(H_mask & (1ULL << rl)) && !(H_mask & (1ULL << rr))) ++cnt;
                }
                c1_mult_mod[r0][r1] = (uint8_t)cnt;
            }
        }
        min_span_thresh[0] = 0;
        min_span_thresh[1] = 0;
        for (int c = 2; c < MAX_C; ++c) {
            min_span_thresh[c] = ((c - 1) / 2) * p + ((c - 1) % 2) * a_p;
        }
    }
};

struct BitWheel {
    u64 M0 = 1;
    u64 W_total = 1;
    std::vector<int> primes;
    int wheel_mod = 1;
    std::vector<u64> wheel_words;
    std::vector<int> extra_primes;
    std::vector<std::vector<u64>> extra_masks;

    void init(const std::vector<int>& ps) {
        primes = ps;
        M0 = 1;
        for (int p : ps) M0 *= (u64)p;
        W_total = (M0 + 63ULL) / 64ULL;

        wheel_mod = 1;
        std::vector<int> w_primes;
        extra_primes.clear();
        for (int p : ps) {
            if (p <= 13) {
                wheel_mod *= p;
                w_primes.push_back(p);
            } else {
                extra_primes.push_back(p);
            }
        }
        wheel_words.assign(wheel_mod, ~0ULL);
        for (int r = 0; r < wheel_mod; ++r) {
            u64 w = ~0ULL;
            for (int b = 0; b < 64; ++b) {
                u64 slot = (u64)r * 64ULL + (u64)b;
                bool ok = true;
                for (int p : w_primes) {
                    int mp = (p + 1) / 6;
                    int rem = (int)(slot % (u64)p);
                    if (rem == mp || rem == p - mp) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) w &= ~(1ULL << b);
            }
            wheel_words[r] = w;
        }
        extra_masks.clear();
        for (int p : extra_primes) {
            int mp = (p + 1) / 6;
            std::vector<u64> m(p, ~0ULL);
            for (int r = 0; r < p; ++r) {
                u64 w = ~0ULL;
                for (int b = 0; b < 64; ++b) {
                    int rem = (int)(((u64)r * 64ULL + (u64)b) % (u64)p);
                    if (rem == mp || rem == p - mp) w &= ~(1ULL << b);
                }
                m[r] = w;
            }
            extra_masks.push_back(std::move(m));
        }
    }

    inline u64 word_at(u64 w_idx) const {
        u64 w = wheel_words[w_idx % (u64)wheel_mod];
        for (size_t k = 0; k < extra_primes.size(); ++k) {
            w &= extra_masks[k][w_idx % (u64)extra_primes[k]];
        }
        if (w_idx + 1 == W_total) {
            u64 rem_bits = M0 - w_idx * 64ULL;
            if (rem_bits < 64ULL) {
                w &= (1ULL << rem_bits) - 1ULL;
            }
        }
        return w;
    }
};

struct StageAccum {
    int max_dim = 0;
    std::vector<std::array<u64, MAX_GB>> hist_by_c;
    u128 dE[MAX_C] = {0};
    u128 dL3[MAX_C] = {0};
    u128 dL4[MAX_C] = {0};
    BestWitness best[MAX_C];
    int min_int_span[MAX_C];
    int max_int_span[MAX_C];
    u64 min_span_attainers[MAX_C] = {0};
    u64 A_cnt = 0, B_cnt = 0, Z_cnt = 0;
    u64 W3_pat[7] = {0};
    u64 W4_cnt = 0;
    int max_c_seen = 0;

    void init(int dim) {
        max_dim = dim;
        hist_by_c.assign(MAX_C, {});
        for (int c = 0; c < MAX_C; ++c) {
            hist_by_c[c].fill(0);
            dE[c] = dL3[c] = dL4[c] = 0;
            best[c] = BestWitness{};
            min_int_span[c] = std::numeric_limits<int>::max();
            max_int_span[c] = 0;
            min_span_attainers[c] = 0;
        }
        A_cnt = B_cnt = Z_cnt = 0;
        for (int i = 0; i < 7; ++i) W3_pat[i] = 0;
        W4_cnt = 0;
        max_c_seen = 0;
    }

    inline void record_span(int c_idx, int span, u64 mult, int thresh) {
        if (c_idx < 2) return;
        if (span < min_int_span[c_idx]) min_int_span[c_idx] = span;
        if (span > max_int_span[c_idx]) max_int_span[c_idx] = span;
        if (span == thresh) min_span_attainers[c_idx] += mult;
    }

    void merge_from(const StageAccum& o) {
        for (int c = 0; c < MAX_C; ++c) {
            for (int d = 0; d < max_dim; ++d) {
                hist_by_c[c][d] += o.hist_by_c[c][d];
            }
            dE[c] += o.dE[c];
            dL3[c] += o.dL3[c];
            dL4[c] += o.dL4[c];
            best[c].merge_from(o.best[c]);
            if (o.min_int_span[c] < min_int_span[c]) min_int_span[c] = o.min_int_span[c];
            if (o.max_int_span[c] > max_int_span[c]) max_int_span[c] = o.max_int_span[c];
            min_span_attainers[c] += o.min_span_attainers[c];
        }
        A_cnt += o.A_cnt;
        B_cnt += o.B_cnt;
        Z_cnt += o.Z_cnt;
        for (int i = 0; i < 7; ++i) W3_pat[i] += o.W3_pat[i];
        W4_cnt += o.W4_cnt;
        if (o.max_c_seen > max_c_seen) max_c_seen = o.max_c_seen;
    }
};

struct alignas(64) ThreadData {
    StageAccum accA;
    StageAccum accB;
    u64 pair_hist_A[MAX_GA][MAX_GA];
    u64 open_base_seen = 0;
    TailLiftStats tail_c3_A;
    TailLiftStats tail_c4_A;
    TailLiftStats tail_cut1_A;
    TailLiftStats tail_cut2_A;
    TailLiftStats tail_half_A;
    TailLiftStats tail_Zp_A;
    TailLiftStats tail_half_or_Zp_A;

    void init(bool two_stage) {
        accA.init(MAX_GA);
        if (two_stage) {
            accB.init(MAX_GB);
            std::memset(pair_hist_A, 0, sizeof(pair_hist_A));
        }
        open_base_seen = 0;
        tail_c3_A = TailLiftStats{};
        tail_c4_A = TailLiftStats{};
        tail_cut1_A = TailLiftStats{};
        tail_cut2_A = TailLiftStats{};
        tail_half_A = TailLiftStats{};
        tail_Zp_A = TailLiftStats{};
        tail_half_or_Zp_A = TailLiftStats{};
    }
};

static inline u128 lift_slot_A(u64 k0, int rA, u64 M0, int pA, u64 inv_M0_pA) {
    int kmod = (int)(k0 % (u64)pA);
    int diff = rA - kmod;
    if (diff < 0) diff += pA;
    u64 tA = ((u64)diff * inv_M0_pA) % (u64)pA;
    return (u128)tA * (u128)M0 + (u128)k0;
}

static inline u128 lift_slot_B(u128 KA, int rB, u128 MA, int pB, u64 inv_MA_pB) {
    int kmod = (int)(KA % (u64)pB);
    int diff = rB - kmod;
    if (diff < 0) diff += pB;
    u64 tB = ((u64)diff * inv_MA_pB) % (u64)pB;
    return (u128)tB * MA + KA;
}

struct RunConfig {
    bool two_stage = false;
    int pA = 0;
    int pB = 0;
    int D_cut_1 = 58;
    int D_cut_2 = 60;
    int D_cut_half = 44;
    u64 M0 = 1;
    u64 O0 = 1;
    u128 MA = 1;
    u128 OA = 1;
    u128 MB = 1;
    u128 OB = 1;
    u64 inv_M0_pA = 1;
    u64 inv_MA_pB = 1;
    StageTables tblA;
    StageTables tblB;
    std::vector<int> base_primes;
};

static inline void next_MA_gap_fwd(
    const uint16_t* step,
    int cur_idx,
    int cur_rA,
    const StageTables& tblA,
    int& out_g,
    int& out_next_idx,
    int& out_next_rA
) {
    int g = step[cur_idx];
    int r = tblA.add_mod[cur_rA][g];
    int j = cur_idx + 1;
    while (__builtin_expect((tblA.H_mask & (1ULL << r)) != 0, 0)) {
        int dj = step[j];
        g += dj;
        r = tblA.add_mod[r][dj];
        ++j;
    }
    out_g = g;
    out_next_idx = j;
    out_next_rA = r;
}

static inline void prev_MA_gap_bwd(
    const uint16_t* step,
    int cur_idx,
    int cur_rA,
    const StageTables& tblA,
    int& out_g,
    int& out_prev_idx,
    int& out_prev_rA
) {
    int g = step[cur_idx - 1];
    int r = tblA.sub_mod[cur_rA][g];
    int j = cur_idx - 1;
    while (__builtin_expect((tblA.H_mask & (1ULL << r)) != 0, 0)) {
        --j;
        int dj = step[j];
        g += dj;
        r = tblA.sub_mod[r][dj];
    }
    out_g = g;
    out_prev_idx = j;
    out_prev_rA = r;
}

static inline void trace_cB_ge2_at_K1(
    const u64* pos,
    const uint16_t* step,
    int idx0,
    int rA0,
    int g_L,
    int g_0,
    int idx2,
    int rA2,
    const RunConfig& cfg,
    StageAccum& accB
) {
    const StageTables& tblA = cfg.tblA;
    const StageTables& tblB = cfg.tblB;
    int hs[2] = {tblB.h1, tblB.h2};
    int gs[16];
    gs[0] = g_L;
    gs[1] = g_0;
    int g_loaded = 2;
    int cur_idx = idx2;
    int cur_rA = rA2;

    for (int hi = 0; hi < 2; ++hi) {
        int s1 = hs[hi];
        int s0 = tblB.sub_mod[s1][g_L];
        if (tblB.H_mask & (1ULL << s0)) continue;
        int s2 = tblB.add_mod[s1][g_0];
        if (!(tblB.H_mask & (1ULL << s2))) continue;

        int cB = 2;
        int s_cur = s2;
        int step_sum = g_L + g_0;
        int int_span = g_0;
        int gi = 2;
        while (true) {
            if (gi >= g_loaded) {
                int ng, nidx, nrA;
                next_MA_gap_fwd(step, cur_idx, cur_rA, tblA, ng, nidx, nrA);
                gs[g_loaded++] = ng;
                cur_idx = nidx;
                cur_rA = nrA;
            }
            int g_next = gs[gi];
            step_sum += g_next;
            int s_next = tblB.add_mod[s_cur][g_next];
            if (__builtin_expect((tblB.H_mask & (1ULL << s_next)) != 0, 0)) {
                int_span += g_next;
                ++cB;
                s_cur = s_next;
                ++gi;
            } else {
                break;
            }
        }
        int c_bucket = (cB < MAX_C) ? cB : (MAX_C - 1);
        if (cB > accB.max_c_seen) accB.max_c_seen = cB;
        assert(step_sum < MAX_GB);
        accB.hist_by_c[c_bucket][step_sum] += 1;

        u64 sum_sq = 0, sum_cu = 0, sum_qu = 0;
        int sub_cnt = cB + 1;
        for (int m = 0; m < sub_cnt; ++m) {
            u64 v = (u64)gs[m];
            u64 v2 = v * v;
            sum_sq += v2;
            sum_cu += v2 * v;
            sum_qu += v2 * v2;
        }
        u64 G = (u64)step_sum;
        u64 G2 = G * G;
        accB.dE[c_bucket] += (u128)(G2 - sum_sq);
        accB.dL3[c_bucket] += (u128)(G2 * G - sum_cu);
        accB.dL4[c_bucket] += (u128)(G2 * G2 - sum_qu);
        accB.record_span(c_bucket, int_span, 1, tblB.min_span_thresh[c_bucket]);

        if (__builtin_expect(step_sum >= accB.best[c_bucket].max_step, 0)) {
            u128 KA0 = lift_slot_A(pos[idx0], rA0, cfg.M0, tblA.p, cfg.inv_M0_pA);
            u128 KB0 = lift_slot_B(KA0, s0, cfg.MA, tblB.p, cfg.inv_MA_pB);
            accB.best[c_bucket].update(step_sum, 1, KB0 + 1, gs, sub_cnt);
        }
    }
}

static void record_tail_lift_to_B(
    const u64* pos,
    const uint16_t* step,
    int idx,
    int rA,
    int g_R,
    int next_idx,
    int next_rA,
    const RunConfig& cfg,
    TailLiftStats& st
) {
    const StageTables& tblA = cfg.tblA;
    const StageTables& tblB = cfg.tblB;
    st.parent_gaps_tagged += 1;
    st.lifted_copies_total += (u64)tblB.p;

    u64 hit_mask = tblB.H_mask;
    int r_right1 = tblB.sub_mod[tblB.h1][g_R];
    int r_right2 = tblB.sub_mod[tblB.h2][g_R];
    hit_mask |= (1ULL << r_right1) | (1ULL << r_right2);
    int n_hit = __builtin_popcountll(hit_mask);
    int n_intact = tblB.p - n_hit;

    if (n_intact > 0) {
        st.copies_by_cB[0] += (u64)n_intact;
        if (g_R >= st.best_by_cB[0].max_step || g_R >= st.best_overall.max_step) {
            u64 intact_mask = ((1ULL << tblB.p) - 1ULL) & ~hit_mask;
            u128 KA_left = lift_slot_A(pos[idx], rA, cfg.M0, tblA.p, cfg.inv_M0_pA);
            u128 min_kv = ~((u128)0);
            u64 m = intact_mask;
            while (m) {
                int rB = __builtin_ctzll(m);
                m &= m - 1;
                u128 kv = lift_slot_B(KA_left, rB, cfg.MA, tblB.p, cfg.inv_MA_pB) + 1;
                if (kv < min_kv) min_kv = kv;
            }
            int sg1[1] = {g_R};
            st.best_by_cB[0].update(g_R, (u64)n_intact, min_kv, sg1, 1);
            st.best_overall.update(g_R, (u64)n_intact, min_kv, sg1, 1);
        }
    }

    u64 hm = hit_mask;
    while (hm) {
        int rB_left = __builtin_ctzll(hm);
        hm &= hm - 1;

        int left_gs[12];
        int n_left = 0;
        int cur_idx_L = idx;
        int cur_rA_L = rA;
        int cur_rB_L = rB_left;
        while (tblB.H_mask & (1ULL << cur_rB_L)) {
            int pg, pidx, prA;
            prev_MA_gap_bwd(step, cur_idx_L, cur_rA_L, tblA, pg, pidx, prA);
            left_gs[n_left++] = pg;
            cur_idx_L = pidx;
            cur_rA_L = prA;
            cur_rB_L = tblB.sub_mod[cur_rB_L][pg];
        }
        int right_gs[12];
        int n_right = 0;
        int cur_idx_R = next_idx;
        int cur_rA_R = next_rA;
        int cur_rB_R = tblB.add_mod[rB_left][g_R];
        while (tblB.H_mask & (1ULL << cur_rB_R)) {
            int ng, nidx, nrA;
            next_MA_gap_fwd(step, cur_idx_R, cur_rA_R, tblA, ng, nidx, nrA);
            right_gs[n_right++] = ng;
            cur_idx_R = nidx;
            cur_rA_R = nrA;
            cur_rB_R = tblB.add_mod[cur_rB_R][ng];
        }
        int cB = n_left + n_right;
        int sg[16];
        int sl = 0;
        int total_step = 0;
        for (int i = n_left - 1; i >= 0; --i) {
            if (sl < 16) sg[sl] = left_gs[i];
            ++sl;
            total_step += left_gs[i];
        }
        if (sl < 16) sg[sl] = g_R;
        ++sl;
        total_step += g_R;
        for (int i = 0; i < n_right; ++i) {
            if (sl < 16) sg[sl] = right_gs[i];
            ++sl;
            total_step += right_gs[i];
        }
        int cb_b = (cB < MAX_C) ? cB : (MAX_C - 1);
        st.copies_by_cB[cb_b] += 1;
        if (cB > st.max_cB_seen) st.max_cB_seen = cB;
        if (total_step >= st.best_by_cB[cb_b].max_step || total_step >= st.best_overall.max_step) {
            u128 KA_st = lift_slot_A(pos[cur_idx_L], cur_rA_L, cfg.M0, tblA.p, cfg.inv_M0_pA);
            u128 KB_st = lift_slot_B(KA_st, cur_rB_L, cfg.MA, tblB.p, cfg.inv_MA_pB);
            st.best_by_cB[cb_b].update(total_step, 1, KB_st + 1, sg, sl);
            st.best_overall.update(total_step, 1, KB_st + 1, sg, sl);
        }
    }
}

static void process_chunk(
    const u64* __restrict__ pos,
    const uint16_t* __restrict__ step,
    int idx_begin,
    int idx_end,
    const RunConfig& cfg,
    ThreadData& td
) {
    const StageTables& tblA = cfg.tblA;
    const StageTables& tblB = cfg.tblB;
    const int pA = tblA.p;
    const int pA_open = pA - 2;
    const u64 HA_mask = tblA.H_mask;
    const bool two_stage = cfg.two_stage;

    u64 chunk_dE_A1 = 0, chunk_dL3_A1 = 0, chunk_dL4_A1 = 0;
    u64 chunk_dE_B2 = 0, chunk_dL3_B2 = 0, chunk_dL4_B2 = 0;

    for (int idx = idx_begin; idx < idx_end; ++idx) {
        const int d_prev = step[idx - 1];
        const int d_cur = step[idx];
        const int d_next = step[idx + 1];

        const int cls_cur = tblA.step_class[d_cur];
        if (__builtin_expect(cls_cur != 0, 0)) {
            if (cls_cur == 1) td.accA.A_cnt += 1;
            else if (cls_cur == 2) td.accA.B_cnt += 1;
            else td.accA.Z_cnt += 1;

            const int cls_next = tblA.step_class[d_next];
            if (__builtin_expect(cls_next != 0, 0)) {
                if (cls_cur == 1 && cls_next == 2) td.accA.W3_pat[0] += 1;
                else if (cls_cur == 2 && cls_next == 1) td.accA.W3_pat[1] += 1;
                else if (cls_cur == 1 && cls_next == 3) td.accA.W3_pat[2] += 1;
                else if (cls_cur == 3 && cls_next == 1) td.accA.W3_pat[3] += 1;
                else if (cls_cur == 2 && cls_next == 3) td.accA.W3_pat[4] += 1;
                else if (cls_cur == 3 && cls_next == 2) td.accA.W3_pat[5] += 1;
                else if (cls_cur == 3 && cls_next == 3) td.accA.W3_pat[6] += 1;

                const int cls_next2 = tblA.step_class[step[idx + 2]];
                if (__builtin_expect(cls_next2 != 0, 0)) {
                    const int hsA[2] = {tblA.h1, tblA.h2};
                    for (int hi = 0; hi < 2; ++hi) {
                        int s1 = tblA.add_mod[hsA[hi]][d_cur];
                        if (!(HA_mask & (1ULL << s1))) continue;
                        int s2 = tblA.add_mod[s1][d_next];
                        if (!(HA_mask & (1ULL << s2))) continue;
                        int s3 = tblA.add_mod[s2][step[idx + 2]];
                        if (HA_mask & (1ULL << s3)) td.accA.W4_cnt += 1;
                    }
                }
            }
        }

        const u64 rmask = tblA.right_ex_d[d_cur];
        const u64 lmask = tblA.left_ex_d[d_prev];
        const int c0_A_cnt = pA_open - __builtin_popcountll(rmask);
        td.accA.hist_by_c[0][d_cur] += (u64)c0_A_cnt;
        if (__builtin_expect(d_cur >= td.accA.best[0].max_step && c0_A_cnt > 0, 0)) {
            u64 m0 = tblA.open_mask & ~rmask;
            u128 min_kv = ~((u128)0);
            while (m0) {
                int r = __builtin_ctzll(m0);
                m0 &= m0 - 1;
                u128 kv = lift_slot_A(pos[idx], r, cfg.M0, pA, cfg.inv_M0_pA) + 1;
                if (kv < min_kv) min_kv = kv;
            }
            int sg1[1] = {d_cur};
            td.accA.best[0].update(d_cur, (u64)c0_A_cnt, min_kv, sg1, 1);
        }

        if (!two_stage) {
            u64 rm = rmask;
            while (rm) {
                int r = __builtin_ctzll(rm);
                rm &= rm - 1;
                int cur = tblA.add_mod[r][d_cur];
                int cur2 = tblA.add_mod[cur][d_next];
                if (__builtin_expect((HA_mask & (1ULL << cur2)) == 0, 1)) {
                    int g_R = d_cur + d_next;
                    td.accA.hist_by_c[1][g_R] += 1;
                    if (1 > td.accA.max_c_seen) td.accA.max_c_seen = 1;
                    u64 a = (u64)d_cur, b = (u64)d_next, ab = a * b, g = (u64)g_R;
                    chunk_dE_A1 += 2ULL * ab;
                    chunk_dL3_A1 += 3ULL * ab * g;
                    chunk_dL4_A1 += 2ULL * ab * (2ULL * (a * a + b * b) + 3ULL * ab);
                    if (__builtin_expect(g_R >= td.accA.best[1].max_step, 0)) {
                        u128 kv = lift_slot_A(pos[idx], r, cfg.M0, pA, cfg.inv_M0_pA) + 1;
                        int sg2[2] = {d_cur, d_next};
                        td.accA.best[1].update(g_R, 1, kv, sg2, 2);
                    }
                } else {
                    int cA = 2;
                    int g_R = d_cur + d_next;
                    int cur_s = cur2;
                    int j = idx + 2;
                    int int_span = d_next;
                    int sg[16];
                    sg[0] = d_cur;
                    sg[1] = d_next;
                    u64 sq0 = (u64)d_cur * d_cur, sq1 = (u64)d_next * d_next;
                    u64 sum_sq = sq0 + sq1;
                    u64 sum_cu = sq0 * d_cur + sq1 * d_next;
                    u64 sum_qu = sq0 * sq0 + sq1 * sq1;
                    while (true) {
                        int dj = step[j];
                        if (cA < 16) sg[cA] = dj;
                        g_R += dj;
                        u64 sq = (u64)dj * dj;
                        sum_sq += sq;
                        sum_cu += sq * dj;
                        sum_qu += sq * sq;
                        cur_s = tblA.add_mod[cur_s][dj];
                        if (HA_mask & (1ULL << cur_s)) {
                            int_span += dj;
                            ++cA;
                            ++j;
                        } else {
                            break;
                        }
                    }
                    int cb = (cA < MAX_C) ? cA : (MAX_C - 1);
                    if (cA > td.accA.max_c_seen) td.accA.max_c_seen = cA;
                    assert(g_R < MAX_GA);
                    td.accA.hist_by_c[cb][g_R] += 1;
                    u64 G = (u64)g_R, G2 = G * G;
                    td.accA.dE[cb] += (u128)(G2 - sum_sq);
                    td.accA.dL3[cb] += (u128)(G2 * G - sum_cu);
                    td.accA.dL4[cb] += (u128)(G2 * G2 - sum_qu);
                    td.accA.record_span(cb, int_span, 1, tblA.min_span_thresh[cb]);
                    if (__builtin_expect(g_R >= td.accA.best[cb].max_step, 0)) {
                        u128 kv = lift_slot_A(pos[idx], r, cfg.M0, pA, cfg.inv_M0_pA) + 1;
                        td.accA.best[cb].update(g_R, 1, kv, sg, cA + 1);
                    }
                }
            }
            continue;
        }

        const u64 emask = lmask | rmask;
        const int bulk_pair_cnt = pA_open - __builtin_popcountll(emask);
        td.pair_hist_A[d_prev][d_cur] += (u64)bulk_pair_cnt;

        if (__builtin_expect(bulk_pair_cnt > 0 && (d_prev + d_cur) >= td.accB.best[1].max_step, 0)) {
            int c1m = tblB.c1_mult_mod[tblB.d_mod[d_prev]][tblB.d_mod[d_cur]];
            if (c1m > 0) {
                u64 bmask = tblA.open_mask & ~emask;
                int hsB[2] = {tblB.h1, tblB.h2};
                int sg2[2] = {d_prev, d_cur};
                u128 min_kv = ~((u128)0);
                while (bmask) {
                    int r = __builtin_ctzll(bmask);
                    bmask &= bmask - 1;
                    int rA0 = tblA.sub_mod[r][d_prev];
                    u128 KA0 = lift_slot_A(pos[idx - 1], rA0, cfg.M0, pA, cfg.inv_M0_pA);
                    for (int hi = 0; hi < 2; ++hi) {
                        int s1 = hsB[hi];
                        int s0 = tblB.sub_mod[s1][d_prev];
                        int s2 = tblB.add_mod[s1][d_cur];
                        if (!(tblB.H_mask & (1ULL << s0)) && !(tblB.H_mask & (1ULL << s2))) {
                            u128 kv = lift_slot_B(KA0, s0, cfg.MA, tblB.p, cfg.inv_MA_pB) + 1;
                            if (kv < min_kv) min_kv = kv;
                        }
                    }
                }
                td.accB.best[1].update(d_prev + d_cur, (u64)bulk_pair_cnt * (u64)c1m, min_kv, sg2, 2);
            }
        }

        if (__builtin_expect(d_cur >= td.accB.best[0].max_step && c0_A_cnt > 0, 0)) {
            u64 m0 = tblA.open_mask & ~rmask;
            u128 min_kv = ~((u128)0);
            u64 tot_ok = 0;
            while (m0) {
                int r = __builtin_ctzll(m0);
                m0 &= m0 - 1;
                u128 KA = lift_slot_A(pos[idx], r, cfg.M0, pA, cfg.inv_M0_pA);
                for (int rB = 0; rB < tblB.p; ++rB) {
                    if (tblB.H_mask & (1ULL << rB)) continue;
                    int r2 = tblB.add_mod[rB][d_cur];
                    if (tblB.H_mask & (1ULL << r2)) continue;
                    ++tot_ok;
                    u128 kv = lift_slot_B(KA, rB, cfg.MA, tblB.p, cfg.inv_MA_pB) + 1;
                    if (kv < min_kv) min_kv = kv;
                }
            }
            if (tot_ok > 0) {
                int sg1[1] = {d_cur};
                td.accB.best[0].update(d_cur, tot_ok, min_kv, sg1, 1);
            }
        }

        if (__builtin_expect((d_cur >= cfg.D_cut_half || tblB.step_class[d_cur] == 3) && c0_A_cnt > 0, 0)) {
            u64 m0 = tblA.open_mask & ~rmask;
            const bool ge_half = (d_cur >= cfg.D_cut_half);
            const bool is_zp = (tblB.step_class[d_cur] == 3);
            const bool ge_cut1 = (d_cur >= cfg.D_cut_1);
            const bool ge_cut2 = (d_cur >= cfg.D_cut_2);
            while (m0) {
                int r = __builtin_ctzll(m0);
                m0 &= m0 - 1;
                int next_rA = tblA.add_mod[r][d_cur];
                record_tail_lift_to_B(pos, step, idx, r, d_cur, idx + 1, next_rA, cfg, td.tail_half_or_Zp_A);
                if (ge_half) record_tail_lift_to_B(pos, step, idx, r, d_cur, idx + 1, next_rA, cfg, td.tail_half_A);
                if (is_zp) record_tail_lift_to_B(pos, step, idx, r, d_cur, idx + 1, next_rA, cfg, td.tail_Zp_A);
                if (ge_cut1) record_tail_lift_to_B(pos, step, idx, r, d_cur, idx + 1, next_rA, cfg, td.tail_cut1_A);
                if (ge_cut2) record_tail_lift_to_B(pos, step, idx, r, d_cur, idx + 1, next_rA, cfg, td.tail_cut2_A);
            }
        }

        const int d_prev2 = step[idx - 2];
        u64 em = emask;
        while (em) {
            const int r = __builtin_ctzll(em);
            em &= em - 1;
            const u64 rbit = 1ULL << r;

            int g_L = d_prev;
            int idx0 = idx - 1;
            int rA0 = tblA.sub_mod[r][d_prev];
            if (lmask & rbit) {
                int rA_back = tblA.sub_mod[rA0][d_prev2];
                if (__builtin_expect((HA_mask & (1ULL << rA_back)) == 0, 1)) {
                    g_L = d_prev + d_prev2;
                    idx0 = idx - 2;
                    rA0 = rA_back;
                } else {
                    prev_MA_gap_bwd(step, idx, r, tblA, g_L, idx0, rA0);
                }
            }

            int g_R = d_cur;
            int idx2 = idx + 1;
            int rA2 = tblA.add_mod[r][d_cur];
            const bool is_rm = (rmask & rbit) != 0;
            if (is_rm) {
                int r_after_next = tblA.add_mod[rA2][d_next];
                if (__builtin_expect((HA_mask & (1ULL << r_after_next)) == 0, 1)) {
                    g_R = d_cur + d_next;
                    idx2 = idx + 2;
                    rA2 = r_after_next;
                    td.accA.hist_by_c[1][g_R] += 1;
                    if (1 > td.accA.max_c_seen) td.accA.max_c_seen = 1;
                    u64 a = (u64)d_cur, b = (u64)d_next, ab = a * b, g = (u64)g_R;
                    chunk_dE_A1 += 2ULL * ab;
                    chunk_dL3_A1 += 3ULL * ab * g;
                    chunk_dL4_A1 += 2ULL * ab * (2ULL * (a * a + b * b) + 3ULL * ab);
                    if (__builtin_expect(g_R >= td.accA.best[1].max_step, 0)) {
                        u128 kv = lift_slot_A(pos[idx], r, cfg.M0, pA, cfg.inv_M0_pA) + 1;
                        int sg2[2] = {d_cur, d_next};
                        td.accA.best[1].update(g_R, 1, kv, sg2, 2);
                    }
                    if (__builtin_expect(g_R >= td.accB.best[0].max_step, 0)) {
                        u128 KA = lift_slot_A(pos[idx], r, cfg.M0, pA, cfg.inv_M0_pA);
                        u128 min_kv = ~((u128)0);
                        int n_ok = 0;
                        for (int rB = 0; rB < tblB.p; ++rB) {
                            if (tblB.H_mask & (1ULL << rB)) continue;
                            int r2 = tblB.add_mod[rB][g_R];
                            if (tblB.H_mask & (1ULL << r2)) continue;
                            ++n_ok;
                            u128 kv = lift_slot_B(KA, rB, cfg.MA, tblB.p, cfg.inv_MA_pB) + 1;
                            if (kv < min_kv) min_kv = kv;
                        }
                        if (n_ok > 0) {
                            int sg1[1] = {g_R};
                            td.accB.best[0].update(g_R, (u64)n_ok, min_kv, sg1, 1);
                        }
                    }
                    if (__builtin_expect(g_R >= cfg.D_cut_half || tblB.step_class[g_R] == 3, 0)) {
                        record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_half_or_Zp_A);
                        if (g_R >= cfg.D_cut_half) record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_half_A);
                        if (tblB.step_class[g_R] == 3) record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_Zp_A);
                        if (g_R >= cfg.D_cut_1) record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_cut1_A);
                        if (g_R >= cfg.D_cut_2) record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_cut2_A);
                    }
                } else {
                    int cA = 2;
                    g_R = d_cur + d_next;
                    int cur_s = r_after_next;
                    int j = idx + 2;
                    int int_span = d_next;
                    int sg[16];
                    sg[0] = d_cur;
                    sg[1] = d_next;
                    u64 sq0 = (u64)d_cur * d_cur, sq1 = (u64)d_next * d_next;
                    u64 sum_sq = sq0 + sq1;
                    u64 sum_cu = sq0 * d_cur + sq1 * d_next;
                    u64 sum_qu = sq0 * sq0 + sq1 * sq1;
                    while (true) {
                        int dj = step[j];
                        if (cA < 16) sg[cA] = dj;
                        g_R += dj;
                        u64 sq = (u64)dj * dj;
                        sum_sq += sq;
                        sum_cu += sq * dj;
                        sum_qu += sq * sq;
                        cur_s = tblA.add_mod[cur_s][dj];
                        if (HA_mask & (1ULL << cur_s)) {
                            int_span += dj;
                            ++cA;
                            ++j;
                        } else {
                            rA2 = cur_s;
                            idx2 = j + 1;
                            break;
                        }
                    }
                    int cb = (cA < MAX_C) ? cA : (MAX_C - 1);
                    if (cA > td.accA.max_c_seen) td.accA.max_c_seen = cA;
                    assert(g_R < MAX_GA);
                    td.accA.hist_by_c[cb][g_R] += 1;
                    u64 G = (u64)g_R, G2 = G * G;
                    td.accA.dE[cb] += (u128)(G2 - sum_sq);
                    td.accA.dL3[cb] += (u128)(G2 * G - sum_cu);
                    td.accA.dL4[cb] += (u128)(G2 * G2 - sum_qu);
                    td.accA.record_span(cb, int_span, 1, tblA.min_span_thresh[cb]);
                    if (__builtin_expect(g_R >= td.accA.best[cb].max_step, 0)) {
                        u128 kv = lift_slot_A(pos[idx], r, cfg.M0, pA, cfg.inv_M0_pA) + 1;
                        td.accA.best[cb].update(g_R, 1, kv, sg, cA + 1);
                    }
                    if (__builtin_expect(g_R >= td.accB.best[0].max_step, 0)) {
                        u128 KA = lift_slot_A(pos[idx], r, cfg.M0, pA, cfg.inv_M0_pA);
                        u128 min_kv = ~((u128)0);
                        int n_ok = 0;
                        for (int rB = 0; rB < tblB.p; ++rB) {
                            if (tblB.H_mask & (1ULL << rB)) continue;
                            int r2 = tblB.add_mod[rB][g_R];
                            if (tblB.H_mask & (1ULL << r2)) continue;
                            ++n_ok;
                            u128 kv = lift_slot_B(KA, rB, cfg.MA, tblB.p, cfg.inv_MA_pB) + 1;
                            if (kv < min_kv) min_kv = kv;
                        }
                        if (n_ok > 0) {
                            int sg1[1] = {g_R};
                            td.accB.best[0].update(g_R, (u64)n_ok, min_kv, sg1, 1);
                        }
                    }
                    if (cA == 3) {
                        record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_c3_A);
                    } else if (cA >= 4) {
                        record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_c4_A);
                    }
                    if (g_R >= cfg.D_cut_half || tblB.step_class[g_R] == 3) {
                        record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_half_or_Zp_A);
                        if (g_R >= cfg.D_cut_half) record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_half_A);
                        if (tblB.step_class[g_R] == 3) record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_Zp_A);
                        if (g_R >= cfg.D_cut_1) record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_cut1_A);
                        if (g_R >= cfg.D_cut_2) record_tail_lift_to_B(pos, step, idx, r, g_R, idx2, rA2, cfg, td.tail_cut2_A);
                    }
                }
            }

            td.pair_hist_A[g_L][g_R] += 1;

            if (__builtin_expect((g_L + g_R) >= td.accB.best[1].max_step, 0)) {
                int c1m = tblB.c1_mult_mod[tblB.d_mod[g_L]][tblB.d_mod[g_R]];
                if (c1m > 0) {
                    u128 KA0 = lift_slot_A(pos[idx0], rA0, cfg.M0, pA, cfg.inv_M0_pA);
                    int hsB[2] = {tblB.h1, tblB.h2};
                    int sg2[2] = {g_L, g_R};
                    u128 min_kv = ~((u128)0);
                    for (int hi = 0; hi < 2; ++hi) {
                        int s1 = hsB[hi];
                        int s0 = tblB.sub_mod[s1][g_L];
                        int s2 = tblB.add_mod[s1][g_R];
                        if (!(tblB.H_mask & (1ULL << s0)) && !(tblB.H_mask & (1ULL << s2))) {
                            u128 kv = lift_slot_B(KA0, s0, cfg.MA, tblB.p, cfg.inv_MA_pB) + 1;
                            if (kv < min_kv) min_kv = kv;
                        }
                    }
                    td.accB.best[1].update(g_L + g_R, (u64)c1m, min_kv, sg2, 2);
                }
            }

            if (is_rm && __builtin_expect(tblB.is_H_step[g_R], 0)) {
                trace_cB_ge2_at_K1(pos, step, idx0, rA0, g_L, g_R, idx2, rA2, cfg, td.accB);
            }
        }

        if (__builtin_expect(tblB.is_H_step[d_cur], 0)) {
            u64 sub1_mask = tblA.open_mask & ~rmask;
            if (__builtin_expect(!tblB.is_H_step[d_next], 1)) {
                u64 r2mask = tblA.right_ex_mod[tblA.d_mod[d_cur + d_next]];
                u64 sb_mask = sub1_mask & ~(lmask | r2mask);
                int sb_cnt = __builtin_popcountll(sb_mask);
                if (sb_cnt > 0) {
                    int hsB[2] = {tblB.h1, tblB.h2};
                    int valid_s_cnt = 0;
                    int valid_s0[2];
                    for (int hi = 0; hi < 2; ++hi) {
                        int s1 = hsB[hi];
                        int s0 = tblB.sub_mod[s1][d_prev];
                        if (tblB.H_mask & (1ULL << s0)) continue;
                        int s2 = tblB.add_mod[s1][d_cur];
                        if (!(tblB.H_mask & (1ULL << s2))) continue;
                        valid_s0[valid_s_cnt++] = s0;
                    }
                    if (valid_s_cnt > 0) {
                        int step_sum = d_prev + d_cur + d_next;
                        u64 tot_mult = (u64)sb_cnt * (u64)valid_s_cnt;
                        if (2 > td.accB.max_c_seen) td.accB.max_c_seen = 2;
                        td.accB.hist_by_c[2][step_sum] += tot_mult;
                        u64 p0 = (u64)d_prev, p1 = (u64)d_cur, p2 = (u64)d_next;
                        u64 sq_sum = p0 * p0 + p1 * p1 + p2 * p2;
                        u64 cu_sum = p0 * p0 * p0 + p1 * p1 * p1 + p2 * p2 * p2;
                        u64 qu_sum = p0 * p0 * p0 * p0 + p1 * p1 * p1 * p1 + p2 * p2 * p2 * p2;
                        u64 G = (u64)step_sum, G2 = G * G;
                        chunk_dE_B2 += (G2 - sq_sum) * tot_mult;
                        chunk_dL3_B2 += (G2 * G - cu_sum) * tot_mult;
                        chunk_dL4_B2 += (G2 * G2 - qu_sum) * tot_mult;
                        td.accB.record_span(2, d_cur, tot_mult, tblB.min_span_thresh[2]);
                        if (__builtin_expect(step_sum >= td.accB.best[2].max_step, 0)) {
                            int sg3[3] = {d_prev, d_cur, d_next};
                            u128 min_kv = ~((u128)0);
                            u64 m = sb_mask;
                            while (m) {
                                int r = __builtin_ctzll(m);
                                m &= m - 1;
                                int rA0 = tblA.sub_mod[r][d_prev];
                                u128 KA0 = lift_slot_A(pos[idx - 1], rA0, cfg.M0, pA, cfg.inv_M0_pA);
                                for (int vi = 0; vi < valid_s_cnt; ++vi) {
                                    u128 kv = lift_slot_B(KA0, valid_s0[vi], cfg.MA, tblB.p, cfg.inv_MA_pB) + 1;
                                    if (kv < min_kv) min_kv = kv;
                                }
                            }
                            td.accB.best[2].update(step_sum, tot_mult, min_kv, sg3, 3);
                        }
                    }
                }
                u64 rem_mask = sub1_mask & (lmask | r2mask);
                while (rem_mask) {
                    int r = __builtin_ctzll(rem_mask);
                    rem_mask &= rem_mask - 1;
                    int g_L = d_prev;
                    int idx0 = idx - 1;
                    int rA0 = tblA.sub_mod[r][d_prev];
                    if (lmask & (1ULL << r)) {
                        prev_MA_gap_bwd(step, idx, r, tblA, g_L, idx0, rA0);
                    }
                    int rA2 = tblA.add_mod[r][d_cur];
                    trace_cB_ge2_at_K1(pos, step, idx0, rA0, g_L, d_cur, idx + 1, rA2, cfg, td.accB);
                }
            } else {
                u64 m = sub1_mask;
                while (m) {
                    int r = __builtin_ctzll(m);
                    m &= m - 1;
                    int g_L = d_prev;
                    int idx0 = idx - 1;
                    int rA0 = tblA.sub_mod[r][d_prev];
                    if (lmask & (1ULL << r)) {
                        prev_MA_gap_bwd(step, idx, r, tblA, g_L, idx0, rA0);
                    }
                    int rA2 = tblA.add_mod[r][d_cur];
                    trace_cB_ge2_at_K1(pos, step, idx0, rA0, g_L, d_cur, idx + 1, rA2, cfg, td.accB);
                }
            }
        }
    }

    td.open_base_seen += (u64)(idx_end - idx_begin);
    td.accA.dE[1] += (u128)chunk_dE_A1;
    td.accA.dL3[1] += (u128)chunk_dL3_A1;
    td.accA.dL4[1] += (u128)chunk_dL4_A1;
    if (two_stage) {
        td.accB.dE[2] += (u128)chunk_dE_B2;
        td.accB.dL3[2] += (u128)chunk_dL3_B2;
        td.accB.dL4[2] += (u128)chunk_dL4_B2;
    }
}

static void finalize_stage_B_from_pair_hist(
    const RunConfig& cfg,
    const u64 pair_hist_A[MAX_GA][MAX_GA],
    const StageAccum& accA,
    StageAccum& accB
) {
    const StageTables& tblB = cfg.tblB;
    const int pB = tblB.p;

    std::array<u64, MAX_GA> row_sum{}, col_sum{};
    for (int g0 = 0; g0 < MAX_GA; ++g0) {
        for (int g1 = 0; g1 < MAX_GA; ++g1) {
            u64 cnt = pair_hist_A[g0][g1];
            if (cnt == 0) continue;
            row_sum[g0] += cnt;
            col_sum[g1] += cnt;
        }
    }
    for (int g = 0; g < MAX_GA; ++g) {
        assert(row_sum[g] == col_sum[g]);
        u64 histA_g = 0;
        for (int c = 0; c < MAX_C; ++c) histA_g += accA.hist_by_c[c][g];
        assert(row_sum[g] == histA_g);
    }

    for (int g = 1; g < MAX_GA; ++g) {
        u64 cnt = row_sum[g];
        if (cnt == 0) continue;
        int cls = tblB.step_class[g];
        int m0 = pB - 4;
        if (cls == 1) {
            accB.A_cnt += cnt;
            m0 = pB - 3;
        } else if (cls == 2) {
            accB.B_cnt += cnt;
            m0 = pB - 3;
        } else if (cls == 3) {
            accB.Z_cnt += cnt;
            m0 = pB - 2;
        }
        accB.hist_by_c[0][g] += cnt * (u64)m0;
    }

    if (accB.best[0].max_step > 0) {
        accB.best[0].mult = accB.hist_by_c[0][accB.best[0].max_step];
    }

    for (int g0 = 1; g0 < MAX_GA; ++g0) {
        int c0 = tblB.step_class[g0];
        int r0 = tblB.d_mod[g0];
        for (int g1 = 1; g1 < MAX_GA; ++g1) {
            u64 cnt = pair_hist_A[g0][g1];
            if (cnt == 0) continue;
            int c1 = tblB.step_class[g1];
            if (c0 != 0 && c1 != 0) {
                if (c0 == 1 && c1 == 2) accB.W3_pat[0] += cnt;
                else if (c0 == 2 && c1 == 1) accB.W3_pat[1] += cnt;
                else if (c0 == 1 && c1 == 3) accB.W3_pat[2] += cnt;
                else if (c0 == 3 && c1 == 1) accB.W3_pat[3] += cnt;
                else if (c0 == 2 && c1 == 3) accB.W3_pat[4] += cnt;
                else if (c0 == 3 && c1 == 2) accB.W3_pat[5] += cnt;
                else if (c0 == 3 && c1 == 3) accB.W3_pat[6] += cnt;
            }
            int m1 = tblB.c1_mult_mod[r0][tblB.d_mod[g1]];
            if (m1 > 0) {
                u64 tot = cnt * (u64)m1;
                int G = g0 + g1;
                assert(G < MAX_GB);
                if (1 > accB.max_c_seen) accB.max_c_seen = 1;
                accB.hist_by_c[1][G] += tot;
                u128 u0 = (u128)g0, u1 = (u128)g1, uG = (u128)G;
                accB.dE[1] += (uG * uG - u0 * u0 - u1 * u1) * tot;
                accB.dL3[1] += (uG * uG * uG - u0 * u0 * u0 - u1 * u1 * u1) * tot;
                accB.dL4[1] += (uG * uG * uG * uG - u0 * u0 * u0 * u0 - u1 * u1 * u1 * u1) * tot;
            }
        }
    }
    if (accB.best[1].max_step > 0) {
        accB.best[1].mult = accB.hist_by_c[1][accB.best[1].max_step];
    }

    u64 w4 = 0;
    for (int c = 4; c < MAX_C; ++c) {
        u64 nc = 0;
        for (int d = 1; d < MAX_GB; ++d) nc += accB.hist_by_c[c][d];
        w4 += (u64)(c - 3) * nc;
    }
    accB.W4_cnt = w4;
}

static void print_witness_json(std::ostream& os, const BestWitness& w) {
    os << "{\"max_step\":" << w.max_step
       << ",\"J\":" << (w.max_step > 0 ? w.max_step - 1 : 0)
       << ",\"mult\":" << w.mult
       << ",\"k_max_void\":\"" << (w.max_step > 0 ? u128_to_str(w.min_k_void) : "0") << "\""
       << ",\"sub_gaps\":[";
    for (int i = 0; i < w.sub_len; ++i) {
        if (i) os << ",";
        os << w.sub_gaps[i];
    }
    os << "]}";
}

static void print_tail_json(std::ostream& os, const TailLiftStats& st) {
    os << "{\"parent_gaps_tagged\":" << st.parent_gaps_tagged
       << ",\"lifted_copies_total\":" << st.lifted_copies_total
       << ",\"max_cB_seen\":" << st.max_cB_seen
       << ",\"copies_by_cB\":[";
    for (int c = 0; c < MAX_C; ++c) {
        if (c) os << ",";
        os << st.copies_by_cB[c];
    }
    os << "],\"best_overall\":";
    print_witness_json(os, st.best_overall);
    os << ",\"best_by_cB\":[";
    for (int c = 0; c < MAX_C; ++c) {
        if (c) os << ",";
        print_witness_json(os, st.best_by_cB[c]);
    }
    os << "]}";
}

static void print_stage_json(
    std::ostream& os,
    int p_prev,
    int p_n,
    u128 period_prev,
    u128 open_prev,
    u128 period_k,
    u128 open_k,
    const StageTables& tbl,
    const StageAccum& acc
) {
    u128 tot_N = 0, tot_L1 = 0, tot_L2 = 0, tot_L3 = 0, tot_L4 = 0;
    u128 tot_dE = 0, tot_dL3 = 0, tot_dL4 = 0;
    u128 tot_struck = 0, tot_c2_fact = 0, tot_c3_fact = 0;
    int global_max_step = 0;
    BestWitness global_best;
    int global_best_c = 0;

    std::array<u64, MAX_C> N_c{};
    std::array<u128, MAX_C> L1_c{}, L2_c{}, L3_c{}, L4_c{};

    for (int c = 0; c < MAX_C; ++c) {
        for (int d = 1; d < acc.max_dim; ++d) {
            u64 cnt = acc.hist_by_c[c][d];
            if (cnt == 0) continue;
            N_c[c] += cnt;
            u128 u = (u128)d;
            u128 u2 = u * u;
            L1_c[c] += u * cnt;
            L2_c[c] += u2 * cnt;
            L3_c[c] += u2 * u * cnt;
            L4_c[c] += u2 * u2 * cnt;
        }
        tot_N += N_c[c];
        tot_L1 += L1_c[c];
        tot_L2 += L2_c[c];
        tot_L3 += L3_c[c];
        tot_L4 += L4_c[c];
        tot_dE += acc.dE[c];
        tot_dL3 += acc.dL3[c];
        tot_dL4 += acc.dL4[c];
        tot_struck += (u128)c * N_c[c];
        if (c >= 2) tot_c2_fact += (u128)(c - 1) * N_c[c];
        if (c >= 3) tot_c3_fact += (u128)(c - 2) * N_c[c];

        if (acc.best[c].max_step > global_max_step) {
            global_max_step = acc.best[c].max_step;
            global_best = acc.best[c];
            global_best_c = c;
        } else if (acc.best[c].max_step == global_max_step && global_max_step > 0) {
            global_best.mult += acc.best[c].mult;
            if (acc.best[c].min_k_void < global_best.min_k_void) {
                global_best.min_k_void = acc.best[c].min_k_void;
                global_best.sub_len = acc.best[c].sub_len;
                for (int i = 0; i < global_best.sub_len; ++i)
                    global_best.sub_gaps[i] = acc.best[c].sub_gaps[i];
                global_best_c = c;
            }
        }
    }

    u64 W3_total = acc.W3_pat[0] + acc.W3_pat[1] + acc.W3_pat[2] + acc.W3_pat[3]
                 + acc.W3_pat[4] + acc.W3_pat[5] + 2ULL * acc.W3_pat[6];

    bool cons_open_ok = (tot_N == open_k);
    bool cons_period_ok = (tot_L1 == period_k);
    bool cons_struck_ok = (tot_struck == (u128)2 * open_prev);
    bool cons_c2_ok = (tot_c2_fact == (u128)(acc.A_cnt + acc.B_cnt + 2ULL * acc.Z_cnt));
    bool cons_c3_ok = (tot_c3_fact == (u128)W3_total);

    os << "{"
       << "\"p_prev\":" << p_prev
       << ",\"p_n\":" << p_n
       << ",\"m_p\":" << tbl.m_p
       << ",\"a_p\":" << tbl.a_p
       << ",\"b_p\":" << tbl.b_p
       << ",\"period_prev\":\"" << u128_to_str(period_prev) << "\""
       << ",\"open_prev\":\"" << u128_to_str(open_prev) << "\""
       << ",\"period_k\":\"" << u128_to_str(period_k) << "\""
       << ",\"open_k\":\"" << u128_to_str(open_k) << "\""
       << ",\"J_twin\":" << (global_max_step - 1)
       << ",\"max_step\":" << global_max_step
       << ",\"max_step_mult\":" << global_best.mult
       << ",\"k_max_void\":\"" << u128_to_str(global_best.min_k_void) << "\""
       << ",\"max_step_c\":" << global_best_c
       << ",\"max_step_sub_gaps\":[";
    for (int i = 0; i < global_best.sub_len; ++i) {
        if (i) os << ",";
        os << global_best.sub_gaps[i];
    }
    os << "],\"max_c_seen\":" << acc.max_c_seen
       << ",\"L1\":\"" << u128_to_str(tot_L1) << "\""
       << ",\"L2\":\"" << u128_to_str(tot_L2) << "\""
       << ",\"L3\":\"" << u128_to_str(tot_L3) << "\""
       << ",\"L4\":\"" << u128_to_str(tot_L4) << "\""
       << ",\"total_dE\":\"" << u128_to_str(tot_dE) << "\""
       << ",\"total_dL3\":\"" << u128_to_str(tot_dL3) << "\""
       << ",\"total_dL4\":\"" << u128_to_str(tot_dL4) << "\""
       << ",\"conservation\":{"
       << "\"open_ok\":" << (cons_open_ok ? "true" : "false")
       << ",\"period_ok\":" << (cons_period_ok ? "true" : "false")
       << ",\"struck_ok\":" << (cons_struck_ok ? "true" : "false")
       << ",\"c2_automaton_ok\":" << (cons_c2_ok ? "true" : "false")
       << ",\"c3_automaton_ok\":" << (cons_c3_ok ? "true" : "false")
       << "}"
       << ",\"automaton\":{"
       << "\"A_p\":" << acc.A_cnt
       << ",\"B_p\":" << acc.B_cnt
       << ",\"Z_p\":" << acc.Z_cnt
       << ",\"W3_total\":" << W3_total
       << ",\"W4_total\":" << acc.W4_cnt
       << ",\"W3_patterns\":{"
       << "\"a_b\":" << acc.W3_pat[0]
       << ",\"b_a\":" << acc.W3_pat[1]
       << ",\"a_0\":" << acc.W3_pat[2]
       << ",\"0_a\":" << acc.W3_pat[3]
       << ",\"b_0\":" << acc.W3_pat[4]
       << ",\"0_b\":" << acc.W3_pat[5]
       << ",\"0_0\":" << acc.W3_pat[6]
       << "}}"
       << ",\"by_c\":[";
    for (int c = 0; c < MAX_C; ++c) {
        if (c) os << ",";
        os << "{"
           << "\"c\":" << c
           << ",\"N_c\":" << N_c[c]
           << ",\"L1_c\":\"" << u128_to_str(L1_c[c]) << "\""
           << ",\"L2_c\":\"" << u128_to_str(L2_c[c]) << "\""
           << ",\"L3_c\":\"" << u128_to_str(L3_c[c]) << "\""
           << ",\"L4_c\":\"" << u128_to_str(L4_c[c]) << "\""
           << ",\"dE_c\":\"" << u128_to_str(acc.dE[c]) << "\""
           << ",\"dL3_c\":\"" << u128_to_str(acc.dL3[c]) << "\""
           << ",\"dL4_c\":\"" << u128_to_str(acc.dL4[c]) << "\""
           << ",\"thresh_min_span\":" << tbl.min_span_thresh[c]
           << ",\"obs_min_span\":" << (N_c[c] > 0 && c >= 2 ? acc.min_int_span[c] : 0)
           << ",\"obs_max_span\":" << (N_c[c] > 0 && c >= 2 ? acc.max_int_span[c] : 0)
           << ",\"min_span_attainers\":" << acc.min_span_attainers[c]
           << ",\"best\":";
        print_witness_json(os, acc.best[c]);
        os << ",\"hist\":[";
        bool first = true;
        for (int d = 1; d < acc.max_dim; ++d) {
            if (acc.hist_by_c[c][d] > 0) {
                if (!first) os << ",";
                first = false;
                os << "[" << d << "," << acc.hist_by_c[c][d] << "]";
            }
        }
        os << "]}";
    }
    os << "]}";
}

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    auto t_start = std::chrono::steady_clock::now();
    std::string mode = argv[1];
    RunConfig cfg;
    bool force_wheel = false;
    for (int i = 1; i < argc; ++i) {
        if (std::string(argv[i]) == "--force-wheel") force_wheel = true;
    }

    int idxA = -1;
    if (mode == "1stage") {
        cfg.two_stage = false;
        cfg.pA = std::atoi(argv[2]);
        idxA = prime_index(cfg.pA);
        if (idxA < 0) return 2;
    } else if (mode == "2stage") {
        if (argc < 4) return 2;
        cfg.two_stage = true;
        cfg.pA = std::atoi(argv[2]);
        cfg.pB = std::atoi(argv[3]);
        idxA = prime_index(cfg.pA);
        int idxB = prime_index(cfg.pB);
        if (idxA < 0 || idxB != idxA + 1) return 2;
        if (argc >= 5 && argv[4][0] != '-') cfg.D_cut_1 = std::atoi(argv[4]);
        if (argc >= 6 && argv[5][0] != '-') cfg.D_cut_2 = std::atoi(argv[5]);
        if (argc >= 7 && argv[6][0] != '-') cfg.D_cut_half = std::atoi(argv[6]);
        else cfg.D_cut_half = cfg.D_cut_1;
    } else {
        return 2;
    }

    cfg.M0 = 1;
    cfg.O0 = 1;
    for (int i = 0; i < idxA; ++i) {
        int q = ALL_PRIMES[i];
        cfg.base_primes.push_back(q);
        cfg.M0 *= (u64)q;
        cfg.O0 *= (u64)(q - 2);
    }
    cfg.MA = (u128)cfg.M0 * (u128)cfg.pA;
    cfg.OA = (u128)cfg.O0 * (u128)(cfg.pA - 2);
    cfg.inv_M0_pA = mod_inv_prime_u64(cfg.M0 % (u64)cfg.pA, (u64)cfg.pA);
    cfg.tblA.init(cfg.pA);

    if (cfg.two_stage) {
        cfg.MB = cfg.MA * (u128)cfg.pB;
        cfg.OB = cfg.OA * (u128)(cfg.pB - 2);
        cfg.inv_MA_pB = mod_inv_prime_u64((u64)(cfg.MA % (u64)cfg.pB), (u64)cfg.pB);
        cfg.tblB.init(cfg.pB);
    }

    ThreadData merged;
    merged.init(cfg.two_stage);

    if (!force_wheel && cfg.M0 <= 2000000ULL) {
        std::vector<u64> open_pos;
        open_pos.reserve(cfg.O0);
        for (u64 k = 0; k < cfg.M0; ++k) {
            bool ok = true;
            for (int q : cfg.base_primes) {
                int mp = (q + 1) / 6;
                int rem = (int)(k % (u64)q);
                if (rem == mp || rem == q - mp) {
                    ok = false;
                    break;
                }
            }
            if (ok) open_pos.push_back(k);
        }
        assert(open_pos.size() == cfg.O0);
        const size_t N = open_pos.size();
        std::vector<u64> pos(PAD_L + N + PAD_R);
        std::vector<uint16_t> step(PAD_L + N + PAD_R);
        for (int i = 0; i < PAD_L; ++i) {
            size_t src = (N - (size_t)((PAD_L - i) % N)) % N;
            pos[i] = open_pos[src];
        }
        for (size_t i = 0; i < N; ++i) pos[PAD_L + i] = open_pos[i];
        for (int i = 0; i < PAD_R; ++i) pos[PAD_L + N + i] = open_pos[(size_t)i % N];
        for (size_t i = 0; i + 1 < pos.size(); ++i) {
            u64 diff = (pos[i + 1] > pos[i]) ? (pos[i + 1] - pos[i]) : (cfg.M0 + pos[i + 1] - pos[i]);
            step[i] = (uint16_t)diff;
        }
        step[pos.size() - 1] = step[PAD_L];
        process_chunk(pos.data(), step.data(), PAD_L, (int)(PAD_L + N), cfg, merged);
    } else {
        BitWheel bw;
        bw.init(cfg.base_primes);
        int n_threads = omp_get_max_threads();
        if (bw.W_total < (u64)n_threads * 64ULL) {
            n_threads = std::max(1, (int)(bw.W_total / 64ULL));
        }
        std::vector<ThreadData> tdata(n_threads);
        for (int t = 0; t < n_threads; ++t) tdata[t].init(cfg.two_stage);

        #pragma omp parallel num_threads(n_threads)
        {
            int tid = omp_get_thread_num();
            u64 w_lo = (bw.W_total * (u64)tid) / (u64)n_threads;
            u64 w_hi = (bw.W_total * (u64)(tid + 1)) / (u64)n_threads;
            ThreadData& td = tdata[tid];

            if (w_lo < w_hi) {
                u64 left_halo[PAD_L];
                int got_l = 0;
                u64 w_cur = (w_lo == 0) ? (bw.W_total - 1) : (w_lo - 1);
                while (got_l < PAD_L) {
                    u64 bits = bw.word_at(w_cur);
                    while (bits && got_l < PAD_L) {
                        int b = 63 - __builtin_clzll(bits);
                        bits &= ~(1ULL << b);
                        left_halo[PAD_L - 1 - got_l] = w_cur * 64ULL + (u64)b;
                        ++got_l;
                    }
                    w_cur = (w_cur == 0) ? (bw.W_total - 1) : (w_cur - 1);
                }

                u64 right_halo[PAD_R];
                int got_r = 0;
                w_cur = (w_hi == bw.W_total) ? 0 : w_hi;
                while (got_r < PAD_R) {
                    u64 bits = bw.word_at(w_cur);
                    while (bits && got_r < PAD_R) {
                        int b = __builtin_ctzll(bits);
                        bits &= bits - 1;
                        right_halo[got_r++] = w_cur * 64ULL + (u64)b;
                    }
                    ++w_cur;
                    if (w_cur == bw.W_total) w_cur = 0;
                }

                constexpr int BUF_CAP = PAD_L + CHUNK_SLOTS + PAD_R + 128;
                u64 pos[BUF_CAP];
                uint16_t step[BUF_CAP];
                for (int i = 0; i < PAD_L; ++i) pos[i] = left_halo[i];
                int n_pos = PAD_L;
                int n_step_ready = 0;

                auto compute_steps = [&](int up_to) {
                    while (n_step_ready + 1 < up_to) {
                        u64 a = pos[n_step_ready];
                        u64 b = pos[n_step_ready + 1];
                        step[n_step_ready] = (uint16_t)((b > a) ? (b - a) : (cfg.M0 + b - a));
                        ++n_step_ready;
                    }
                };

                int i_wm = (int)(w_lo % (u64)bw.wheel_mod);
                const int wm = bw.wheel_mod;
                const int n_ex = (int)bw.extra_primes.size();
                int ex_idx[8] = {0};
                int ex_mod[8] = {0};
                for (int k = 0; k < n_ex; ++k) {
                    ex_mod[k] = bw.extra_primes[k];
                    ex_idx[k] = (int)(w_lo % (u64)ex_mod[k]);
                }

                for (u64 w_idx = w_lo; w_idx < w_hi; ++w_idx) {
                    u64 w = bw.wheel_words[i_wm];
                    if (++i_wm == wm) i_wm = 0;
                    for (int k = 0; k < n_ex; ++k) {
                        w &= bw.extra_masks[k][ex_idx[k]];
                        if (++ex_idx[k] == ex_mod[k]) ex_idx[k] = 0;
                    }
                    if (__builtin_expect(w_idx + 1 == bw.W_total, 0)) {
                        u64 rem_bits = cfg.M0 - w_idx * 64ULL;
                        if (rem_bits < 64ULL) w &= (1ULL << rem_bits) - 1ULL;
                    }
                    u64 base_slot = w_idx * 64ULL;
                    while (w) {
                        int b = __builtin_ctzll(w);
                        w &= w - 1;
                        pos[n_pos++] = base_slot + (u64)b;
                    }
                    if (__builtin_expect(n_pos >= PAD_L + CHUNK_SLOTS + PAD_R, 0)) {
                        compute_steps(n_pos);
                        int proc_end = n_pos - PAD_R;
                        process_chunk(pos, step, PAD_L, proc_end, cfg, td);
                        int keep_from = proc_end - PAD_L;
                        int keep_len = n_pos - keep_from;
                        std::memmove(pos, pos + keep_from, (size_t)keep_len * sizeof(u64));
                        std::memmove(step, step + keep_from, (size_t)(keep_len - 1) * sizeof(uint16_t));
                        n_pos = keep_len;
                        n_step_ready = keep_len - 1;
                    }
                }
                int owned_end = n_pos;
                for (int i = 0; i < PAD_R; ++i) pos[n_pos++] = right_halo[i];
                compute_steps(n_pos);
                if (owned_end > PAD_L) {
                    process_chunk(pos, step, PAD_L, owned_end, cfg, td);
                }
            }
        }

        for (int t = 0; t < n_threads; ++t) {
            merged.open_base_seen += tdata[t].open_base_seen;
            merged.accA.merge_from(tdata[t].accA);
            if (cfg.two_stage) {
                merged.accB.merge_from(tdata[t].accB);
                for (int g0 = 0; g0 < MAX_GA; ++g0) {
                    for (int g1 = 0; g1 < MAX_GA; ++g1) {
                        merged.pair_hist_A[g0][g1] += tdata[t].pair_hist_A[g0][g1];
                    }
                }
                merged.tail_c3_A.merge_from(tdata[t].tail_c3_A);
                merged.tail_c4_A.merge_from(tdata[t].tail_c4_A);
                merged.tail_cut1_A.merge_from(tdata[t].tail_cut1_A);
                merged.tail_cut2_A.merge_from(tdata[t].tail_cut2_A);
                merged.tail_half_A.merge_from(tdata[t].tail_half_A);
                merged.tail_Zp_A.merge_from(tdata[t].tail_Zp_A);
                merged.tail_half_or_Zp_A.merge_from(tdata[t].tail_half_or_Zp_A);
            }
        }
    }

    assert(merged.open_base_seen == cfg.O0);

    if (cfg.two_stage) {
        finalize_stage_B_from_pair_hist(cfg, merged.pair_hist_A, merged.accA, merged.accB);
    }

    auto t_end = std::chrono::steady_clock::now();
    double elapsed_ms = std::chrono::duration<double, std::milli>(t_end - t_start).count();

    int p_prev_A = (idxA > 0) ? ALL_PRIMES[idxA - 1] : 3;
    std::ostringstream os;
    os << "{\"mode\":\"" << mode << "\""
       << ",\"elapsed_ms\":" << elapsed_ms
       << ",\"open_base_verified\":" << merged.open_base_seen
       << ",\"stage_A\":";
    print_stage_json(os, p_prev_A, cfg.pA, cfg.M0, cfg.O0, cfg.MA, cfg.OA, cfg.tblA, merged.accA);
    if (cfg.two_stage) {
        os << ",\"stage_B\":";
        print_stage_json(os, cfg.pA, cfg.pB, cfg.MA, cfg.OA, cfg.MB, cfg.OB, cfg.tblB, merged.accB);
        os << ",\"pair_hist_A\":[";
        bool first_ph = true;
        for (int g0 = 1; g0 < MAX_GA; ++g0) {
            for (int g1 = 1; g1 < MAX_GA; ++g1) {
                u64 cnt = merged.pair_hist_A[g0][g1];
                if (cnt > 0) {
                    if (!first_ph) os << ",";
                    first_ph = false;
                    os << "[" << g0 << "," << g1 << "," << cnt << "]";
                }
            }
        }
        os << "],\"tail_lift_A_to_B\":{"
           << "\"D_cut_1\":" << cfg.D_cut_1
           << ",\"D_cut_2\":" << cfg.D_cut_2
           << ",\"D_cut_half\":" << cfg.D_cut_half
           << ",\"from_c3_A\":";
        print_tail_json(os, merged.tail_c3_A);
        os << ",\"from_c4_A\":";
        print_tail_json(os, merged.tail_c4_A);
        os << ",\"from_D_ge_cut1_A\":";
        print_tail_json(os, merged.tail_cut1_A);
        os << ",\"from_D_ge_cut2_A\":";
        print_tail_json(os, merged.tail_cut2_A);
        os << ",\"from_D_ge_half_A\":";
        print_tail_json(os, merged.tail_half_A);
        os << ",\"from_Zp_edge_A\":";
        print_tail_json(os, merged.tail_Zp_A);
        os << ",\"from_D_ge_half_or_Zp_A\":";
        print_tail_json(os, merged.tail_half_or_Zp_A);
        os << "}";
    }
    os << "}\n";
    std::cout << os.str();
    return 0;
}
"""


# ---------------------------------------------------------------------------
# Helpers & Native Operator Counters
# ---------------------------------------------------------------------------


def frac_dict(fr: Fraction, digits: int = 8) -> Dict[str, Any]:
    return {
        "num": fr.numerator,
        "den": fr.denominator,
        "decimal": round(float(fr), digits),
    }


def ensure_cpp_binary() -> str:
    """Compile C++17 binary strictly outside `.git` if missing or source changed."""
    EXT_BIN_DIR.mkdir(parents=True, exist_ok=True)
    src_hash = hashlib.sha256(CPP_SOURCE.encode("utf-8")).hexdigest()
    if EXT_BIN_PATH.is_file() and EXT_BIN_STAMP.is_file():
        if EXT_BIN_STAMP.read_text(encoding="utf-8").strip() == src_hash:
            return src_hash
    cmd = [
        "g++",
        "-O3",
        "-march=native",
        "-fopenmp",
        "-std=c++17",
        "-Wall",
        "-Wextra",
        "-x",
        "c++",
        "-",
        "-o",
        str(EXT_BIN_PATH),
    ]
    res = subprocess.run(cmd, input=CPP_SOURCE, text=True, capture_output=True, check=False)
    if res.returncode != 0:
        raise RuntimeError(f"C++17 compile failed:\n{res.stderr}")
    EXT_BIN_STAMP.write_text(src_hash + "\n", encoding="utf-8")
    return src_hash


def run_cpp(args: Sequence[str], receipts: Dict[str, int]) -> Dict[str, Any]:
    receipts["cpp_crt163_2stage_runs"] += 1
    out = subprocess.check_output([str(EXT_BIN_PATH)] + list(args), text=True)
    return json.loads(out)


def twin_window_bounds(p_n: int, p_next: int) -> Tuple[int, int, int, int]:
    """Return `(k_lo, k_hi, W_twin_strict, W_twin_floor)` for twin window `(p_n, p_next^2)`."""
    k_lo = (p_n + 1) // 6 + 1
    k_hi = (p_next * p_next - 2) // 6
    w_strict = k_hi - k_lo + 1
    w_floor = (p_next * p_next - p_n) // 6
    return k_lo, k_hi, w_strict, w_floor


def total_hist_from_stage(st: Dict[str, Any]) -> Dict[int, int]:
    h: Dict[int, int] = {}
    for entry in st["by_c"]:
        for d, cnt in entry["hist"]:
            h[d] = h.get(d, 0) + cnt
    return h


def exact_2state_markov_mgf(
    h_prev: Dict[int, int],
    open_prev: int,
    p: int,
    a_p: int,
    b_p: int,
    lam: float,
) -> Dict[str, Any]:
    """Closed-form 2-state `+/-6^{-1} mod p` Markov/CRT renewal MGF + HM2 Tier-1 closed form."""
    m_prev = sum(cnt * math.exp(lam * d) for d, cnt in h_prev.items()) / open_prev
    a_lam = sum(cnt * math.exp(lam * d) for d, cnt in h_prev.items() if (d % p) == a_p) / open_prev
    b_lam = sum(cnt * math.exp(lam * d) for d, cnt in h_prev.items() if (d % p) == b_p) / open_prev
    z_lam = sum(cnt * math.exp(lam * d) for d, cnt in h_prev.items() if (d % p) == 0) / open_prev
    e_minus = m_prev - z_lam - a_lam
    e_plus = m_prev - z_lam - b_lam
    m_c0 = ((p - 4) * m_prev + a_lam + b_lam + 2.0 * z_lam) / (p - 2)
    denom = (1.0 - z_lam) ** 2 - a_lam * b_lam
    m_ge1 = (
        2.0 * (1.0 - z_lam) * e_minus * e_plus
        + a_lam * e_plus * e_plus
        + b_lam * e_minus * e_minus
    ) / ((p - 2) * denom)
    m_mk2 = m_c0 + m_ge1
    q_f = 2.0 / p
    m_indep = ((1.0 - q_f) * m_prev) / (1.0 - q_f * m_prev)

    # HM2 exact closed-form Tier-1 identity:
    # M_Markov2(lam) - M_indep(lam) == ((M - 1)^2 / (p - 2)) * (N_span - D_indep)
    n_span = (a_lam + b_lam + 2.0 * z_lam * (1.0 - z_lam) + 2.0 * a_lam * b_lam) / denom
    d_indep = (4.0 * m_prev) / (p - 2.0 * m_prev)
    r_span = n_span / d_indep if d_indep > 0.0 else 0.0
    closed_form_rhs = ((m_prev - 1.0) ** 2 / (p - 2.0)) * (n_span - d_indep)
    closed_form_resid = abs((m_mk2 - m_indep) - closed_form_rhs)

    # Per-order c=0..4 decomposition of the 2-state Markov operator
    v_minus = e_plus / (p - 2)
    v_plus = e_minus / (p - 2)
    per_c_raw: Dict[str, float] = {"c0": m_c0}
    for c_idx in range(1, 5):
        per_c_raw[f"c{c_idx}"] = v_minus * e_minus + v_plus * e_plus
        v_minus, v_plus = v_minus * z_lam + v_plus * b_lam, v_minus * a_lam + v_plus * z_lam

    return {
        "m_mk2": m_mk2,
        "m_prev": m_prev,
        "m_indep": m_indep,
        "a_lam": a_lam,
        "b_lam": b_lam,
        "z_lam": z_lam,
        "denom": denom,
        "n_span": n_span,
        "d_indep": d_indep,
        "r_span": r_span,
        "closed_form_rhs": closed_form_rhs,
        "closed_form_resid": closed_form_resid,
        "per_c_raw": per_c_raw,
        "per_c": {k: round(v, 10) for k, v in per_c_raw.items()},
    }


def analyze_stage(
    st_prev: Dict[str, Any],
    st: Dict[str, Any],
    p_next: int,
    active_primes: Sequence[int],
    burau: ShadowWaveBurauEngine,
    receipts: Dict[str, int],
    pair_hist_prev: Sequence[Sequence[int]] | None = None,
) -> Dict[str, Any]:
    """Full exact rational moments, deficit cascade, two-tier MGF + Tier-1 R_span,
    zero-cost `pair_hist_A` covariance, & M4 Farey."""
    p_prev = st["p_prev"]
    p_n = st["p_n"]
    a_p = st["a_p"]
    b_p = st["b_p"]
    m_p = st["m_p"]
    P_prev = int(st_prev["period_k"])
    O_prev = int(st_prev["open_k"])
    P_n = int(st["period_k"])
    O_n = int(st["open_k"])
    L1_prev = int(st_prev["L1"])
    L2_prev = int(st_prev["L2"])
    L3_prev = int(st_prev["L3"])
    L4_prev = int(st_prev["L4"])
    L1_n = int(st["L1"])
    L2_n = int(st["L2"])
    L3_n = int(st["L3"])
    L4_n = int(st["L4"])
    dE = int(st["total_dE"])
    dL3 = int(st["total_dL3"])
    dL4 = int(st["total_dL4"])

    # Exact integer L^k transition identities
    lk_identities_ok = (
        L1_n == p_n * L1_prev
        and L2_n == p_n * L2_prev + dE
        and L3_n == p_n * L3_prev + dL3
        and L4_n == p_n * L4_prev + dL4
    )
    receipts["exact_rational_moment_checks"] += 1

    mu_prev = Fraction(P_prev, O_prev)
    mu_n = Fraction(P_n, O_n)
    R_prev = Fraction(L2_prev, O_prev) / (mu_prev**2)
    S3_prev = Fraction(L3_prev, O_prev) / (mu_prev**3)
    S4_prev = Fraction(L4_prev, O_prev) / (mu_prev**4)
    R_n = Fraction(L2_n, O_n) / (mu_n**2)
    S3_n = Fraction(L3_n, O_n) / (mu_n**3)
    S4_n = Fraction(L4_n, O_n) / (mu_n**4)

    alpha_n = Fraction(dE, 4 * O_prev) / (mu_prev**2)
    beta3_n = Fraction(dL3, 24 * O_prev) / (mu_prev**3)
    gamma4_n = Fraction(dL4, 144 * O_prev) / (mu_prev**4)

    q_rate = Fraction(2, p_n)
    one_m_q = 1 - q_rate
    lhs2 = 2 - R_n
    rhs2 = one_m_q * (2 - R_prev) + Fraction(4, p_n) * (1 - one_m_q * alpha_n)
    lhs3 = 6 - S3_n
    rhs3 = (one_m_q**2) * (6 - S3_prev) + Fraction(24, p_n) * (
        Fraction(p_n - 1, p_n) - (one_m_q**2) * beta3_n
    )
    lhs4 = 24 - S4_n
    rhs4 = (one_m_q**3) * (24 - S4_prev) + Fraction(144, p_n) * (
        1 - Fraction(2, p_n) + Fraction(4, 3 * p_n * p_n) - (one_m_q**3) * gamma4_n
    )
    cascade_zero_residual = (lhs2 == rhs2) and (lhs3 == rhs3) and (lhs4 == rhs4)

    # Exact parent adjacent-gap correlation from zero-cost `pair_hist_A`
    parent_pair_cov: Dict[str, Any] = {}
    if pair_hist_prev is not None:
        tot_pairs = sum(int(cnt) for _, _, cnt in pair_hist_prev)
        sum_prod = sum(int(g0) * int(g1) * int(cnt) for g0, g1, cnt in pair_hist_prev)
        e_prod = Fraction(sum_prod, O_prev)
        cov_d = e_prod - mu_prev * mu_prev
        var_d = Fraction(L2_prev, O_prev) - mu_prev * mu_prev
        rho_1 = cov_d / var_d if var_d > 0 else Fraction(0)
        parent_pair_cov = {
            "pair_count_verified": (tot_pairs == O_prev),
            "distinct_nonzero_pairs": len(pair_hist_prev),
            "E_d0_d1": frac_dict(e_prod, 8),
            "Cov_d0_d1": frac_dict(cov_d, 8),
            "Var_d": frac_dict(var_d, 8),
            "pearson_rho_1": frac_dict(rho_1, 8),
            "strictly_negative_autocorr": (cov_d < 0),
        }

    # Build exact c1_mult_mod[r0][r1] table for pair_hist_prev cross-verification of M_ON[c1]
    h_set = {m_p, p_n - m_p}
    c1_mult_table: Dict[Tuple[int, int], int] = {}
    for r0 in range(p_n):
        for r1 in range(p_n):
            cnt_s = 0
            for s in h_set:
                if ((s - r0) % p_n) not in h_set and ((s + r1) % p_n) not in h_set:
                    cnt_s += 1
            c1_mult_table[(r0, r1)] = cnt_s

    # Exact MGF + 2-state Markov/CRT projection + Tier-1 R_span + Tier-2 pair_hist covariance
    h_prev = total_hist_from_stage(st_prev)
    h_cur = total_hist_from_stage(st)
    mu_f = float(mu_n)
    q_f = 2.0 / p_n
    norm_zero = exact_2state_markov_mgf(h_prev, O_prev, p_n, a_p, b_p, 0.0)["m_mk2"]
    markov2_norm_ok = abs(norm_zero - 1.0) < 1e-12

    mgf_table: Dict[str, Any] = {}
    for th in (0.50, 0.75, 0.90, 1.00):
        lam = th / mu_f
        mk = exact_2state_markov_mgf(h_prev, O_prev, p_n, a_p, b_p, lam)
        receipts["tier1_closed_form_mgf_checks"] += 1
        m_mk2 = mk["m_mk2"]
        m_prev_at_lam = mk["m_prev"]
        m_indep = mk["m_indep"]
        m_on = sum(cnt * math.exp(lam * d) for d, cnt in h_cur.items()) / O_n
        per_c_on_raw: Dict[str, float] = {}
        per_c_on: Dict[str, float] = {}
        per_c_indep: Dict[str, float] = {}
        for c_idx in range(5):
            entry = st["by_c"][c_idx]
            val_on = sum(cnt * math.exp(lam * d) for d, cnt in entry["hist"]) / O_n
            per_c_on_raw[f"c{c_idx}"] = val_on
            per_c_on[f"c{c_idx}"] = round(val_on, 10)
            per_c_indep[f"c{c_idx}"] = round(
                (1.0 - q_f) * (q_f**c_idx) * (m_prev_at_lam ** (c_idx + 1)), 10
            )
        delta_tot = m_on - m_indep
        span_drop = m_mk2 - m_indep
        corr_drop = m_on - m_mk2

        # Exponential-tilt algebraic closure check for Tier-1 numerator A + B + 2*Z
        th1 = 1.00 if th < 1.00 else 1.25
        lam1 = th1 / mu_f
        dlam = lam1 - lam
        mk1 = exact_2state_markov_mgf(h_prev, O_prev, p_n, a_p, b_p, lam1)
        m_prev_lam1 = mk1["m_prev"]
        ab2z_exact = mk["a_lam"] + mk["b_lam"] + 2.0 * mk["z_lam"]
        eps_a = math.exp(-dlam * a_p)
        eps_b = math.exp(-dlam * b_p)
        eps_p = math.exp(-dlam * p_n)
        termwise_tilt_ok = (
            mk["a_lam"] <= eps_a * mk1["a_lam"] + 1e-15
            and mk["b_lam"] <= eps_b * mk1["b_lam"] + 1e-15
            and mk["z_lam"] <= eps_p * mk1["z_lam"] + 1e-15
        )
        tilt_bound_uncond = max(eps_a, 2.0 * eps_p) * m_prev_lam1
        tilt_bound_hm2_ap = eps_a * m_prev_lam1
        tilt_closure_ok = termwise_tilt_ok and (ab2z_exact <= tilt_bound_uncond + 1e-15)

        # Zero-cost pair_hist_A exponential covariance & Tier-2 c=1 isolation
        tier2_cov: Dict[str, Any] = {}
        if pair_hist_prev is not None:
            receipts["pair_hist_covariance_checks"] += 1
            e_exp_pair = 0.0
            c1_from_pairs = 0.0
            for g0, g1, cnt in pair_hist_prev:
                w_exp = cnt * math.exp(lam * (g0 + g1))
                e_exp_pair += w_exp
                m1 = c1_mult_table[(g0 % p_n, g1 % p_n)]
                if m1 > 0:
                    c1_from_pairs += m1 * w_exp
            e_exp_pair /= O_prev
            c1_from_pairs /= O_n
            cov_exp = e_exp_pair - (m_prev_at_lam * m_prev_at_lam)
            scaled_cov = (2.0 / (p_n - 2.0)) * cov_exp
            c1_diff = per_c_on_raw["c1"] - mk["per_c_raw"]["c1"]
            c1_pair_parity_resid = abs(c1_from_pairs - per_c_on_raw["c1"])
            c1_share_pct = round(100.0 * c1_diff / corr_drop, 2) if corr_drop != 0.0 else 0.0
            scaled_cov_ratio = round(scaled_cov / corr_drop, 6) if corr_drop != 0.0 else 0.0
            exact_p11_cov_eq = (
                abs(c1_diff - scaled_cov) < 1e-13
                if (mk["a_lam"] == 0.0 and mk["b_lam"] == 0.0 and mk["z_lam"] == 0.0)
                else None
            )
            tier2_cov = {
                "cov_exp_parent": round(cov_exp, 10),
                "cov_exp_strictly_negative": (cov_exp < 0.0),
                "scaled_cov_2_over_pm2": round(scaled_cov, 10),
                "c1_diff_ON_minus_Markov2": round(c1_diff, 10),
                "c1_pair_hist_parity_resid": c1_pair_parity_resid,
                "c1_pair_hist_parity_ok": (c1_pair_parity_resid < 1e-12),
                "c1_share_of_tier2_pct": c1_share_pct,
                "scaled_cov_over_tier2_ratio": scaled_cov_ratio,
                "exact_zero_arc_cov_identity_ok": exact_p11_cov_eq,
            }

        key = f"theta_{th:.2f}".replace(".", "_")
        pois_fp = None if th >= 1.0 else round(1.0 / (1.0 - th), 8)
        mgf_table[key] = {
            "theta": th,
            "M_prev_at_lam": round(m_prev_at_lam, 8),
            "M_ON": round(m_on, 8),
            "M_Markov2": round(m_mk2, 8),
            "M_indep_one_step": round(m_indep, 8),
            "poisson_fixed_point": pois_fp,
            "M_ON_lt_M_Markov2": (m_on < m_mk2),
            "M_Markov2_lt_M_indep": (m_mk2 < m_indep),
            "M_ON_lt_M_indep": (m_on < m_indep),
            "M_ON_lt_poisson": (True if pois_fp is None else (m_on < pois_fp)),
            "contraction_delta_ON_minus_indep": round(delta_tot, 8),
            "span_drop_Markov2_minus_indep": round(span_drop, 8),
            "corr_drop_ON_minus_Markov2": round(corr_drop, 8),
            "span_share_pct": round(100.0 * span_drop / delta_tot, 2) if delta_tot != 0 else 0.0,
            "corr_share_pct": round(100.0 * corr_drop / delta_tot, 2) if delta_tot != 0 else 0.0,
            "tier1_closed_form": {
                "A_lam": round(mk["a_lam"], 10),
                "B_lam": round(mk["b_lam"], 10),
                "Z_lam": round(mk["z_lam"], 10),
                "N_span": round(mk["n_span"], 10),
                "D_indep": round(mk["d_indep"], 10),
                "R_span": round(mk["r_span"], 8),
                "R_span_lt_1": (mk["r_span"] < 1.0),
                "closed_form_rhs": round(mk["closed_form_rhs"], 10),
                "closed_form_residual": mk["closed_form_resid"],
                "closed_form_zero_residual_ok": (mk["closed_form_resid"] < 1e-13),
                "tilt_theta_1": th1,
                "ab2z_exact": round(ab2z_exact, 10),
                "tilt_bound_uncond": round(tilt_bound_uncond, 10),
                "tilt_bound_hm2_ap": round(tilt_bound_hm2_ap, 10),
                "ab2z_le_hm2_ap_bound": (ab2z_exact <= tilt_bound_hm2_ap + 1e-15),
                "asymptotic_2exp_bp_le_1": (2.0 * eps_b <= 1.0),
                "tilt_closure_ok": tilt_closure_ok,
            },
            "tier2_pair_hist_covariance": tier2_cov,
            "per_order_M_ON": per_c_on,
            "per_order_M_Markov2": mk["per_c"],
            "per_order_M_indep": per_c_indep,
        }

    # Exact W_twin and M4 Farey overtone separation + w_orth zero-DC audit
    k_lo, k_hi, w_strict, w_floor = twin_window_bounds(p_n, p_next)
    delta_min = Fraction(1, p_prev * p_n)
    b1_linear = Fraction(0)
    w_orth_zero_dc_ok = True
    for q in active_primes:
        mq = (q + 1) // 6
        bq = q - 2 * mq
        # Verify w_orth zero-DC & peak interval oscillation on 1 period of q
        s_dc = 0
        run = 0
        min_run = 0
        max_run = 0
        for k in range(q):
            val = w_orth(q, k, mq) + w_orth(q, k, q - mq)
            receipts["w_orth_calls"] += 2
            s_dc += val
            run += val
            if run < min_run:
                min_run = run
            if run > max_run:
                max_run = run
        if s_dc != 0 or (max_run - min_run) != 2 * (bq - 1):
            w_orth_zero_dc_ok = False
        b1_linear += Fraction(2 * (bq - 1), q - 2)
    receipts["m4_farey_audits"] += 1

    # Verify #049/#052 strike_coalescence on champion sub-gaps
    champ_sub = st["max_step_sub_gaps"]
    open_sub = [g - 1 for g in champ_sub]
    coal = burau.strike_coalescence(open_sub)
    receipts["burau_engine_calls"] += 1
    coal_exact = (coal["G_merged"] == st["J_twin"]) and coal["bound_holds"]

    # Naive independent geometric thinning counts at this prime
    naive_by_c: Dict[str, Any] = {}
    for c_idx in range(6):
        n_ind = O_n * (1.0 - q_f) * (q_f**c_idx)
        actual_n = st["by_c"][c_idx]["N_c"]
        supp = (n_ind / actual_n) if actual_n > 0 else None
        naive_by_c[f"c{c_idx}"] = {
            "actual_N_c": actual_n,
            "naive_indep_N_c": round(n_ind, 2),
            "suppression_indep_over_actual": (round(supp, 4) if supp is not None else "INF_EXTINCT"),
            "J_c": st["by_c"][c_idx]["best"]["J"],
            "max_step_c": st["by_c"][c_idx]["best"]["max_step"],
            "mult_c": st["by_c"][c_idx]["best"]["mult"],
            "k_max_void_c": int(st["by_c"][c_idx]["best"]["k_max_void"]),
            "sub_gaps_c": st["by_c"][c_idx]["best"]["sub_gaps"],
            "dE_c": int(st["by_c"][c_idx]["dE_c"]),
            "dL3_c": int(st["by_c"][c_idx]["dL3_c"]),
            "dL4_c": int(st["by_c"][c_idx]["dL4_c"]),
            "L2_c": int(st["by_c"][c_idx]["L2_c"]),
            "L3_c": int(st["by_c"][c_idx]["L3_c"]),
            "L4_c": int(st["by_c"][c_idx]["L4_c"]),
            "thresh_min_span": st["by_c"][c_idx]["thresh_min_span"],
            "obs_min_span": st["by_c"][c_idx]["obs_min_span"],
            "obs_max_span": st["by_c"][c_idx]["obs_max_span"],
            "min_span_attainers": st["by_c"][c_idx]["min_span_attainers"],
        }

    th075_ub_C4 = (4.0 / 3.0) * mu_f * math.log(4.0 * O_n)
    th075_ub_exact = (4.0 / 3.0) * mu_f * math.log(mgf_table["theta_0_75"]["M_ON"] * O_n)
    gumbel_mu_ln = mu_f * math.log(O_n)

    return {
        "p_prev": p_prev,
        "p_n": p_n,
        "p_next": p_next,
        "m_p": st["m_p"],
        "a_p_short_arc": a_p,
        "b_p_long_arc": b_p,
        "p_mod_30": p_n % 30,
        "p_mod_210": p_n % 210,
        "period_prev": P_prev,
        "open_prev": O_prev,
        "period_k": P_n,
        "open_k": O_n,
        "W_twin_canonical": w_strict,
        "W_twin_strict": w_strict,
        "W_twin_floor_formula": w_floor,
        "window_k_range_strict": [k_lo, k_hi],
        "J_twin": st["J_twin"],
        "max_step": st["max_step"],
        "max_step_mult": st["max_step_mult"],
        "k_max_void": int(st["k_max_void"]),
        "max_step_c": st["max_step_c"],
        "max_step_sub_gaps": champ_sub,
        "J_lt_W_strict": (st["J_twin"] < w_strict),
        "J_over_W_strict": round(st["J_twin"] / w_strict, 6),
        "J_over_W_floor": round(st["J_twin"] / w_floor, 6),
        "conservation": st["conservation"],
        "lk_identities_ok": lk_identities_ok,
        "strike_coalescence_exact": coal_exact,
        "mean_step_mu": frac_dict(mu_n, 8),
        "L2": L2_n,
        "L3": L3_n,
        "L4": L4_n,
        "total_dE": dE,
        "total_dL3": dL3,
        "total_dL4": dL4,
        "R_n_eq_S2": frac_dict(R_n, 8),
        "S3": frac_dict(S3_n, 8),
        "S4": frac_dict(S4_n, 8),
        "alpha_n": frac_dict(alpha_n, 8),
        "beta3_n": frac_dict(beta3_n, 8),
        "gamma4_n": frac_dict(gamma4_n, 8),
        "cascade_zero_residual": cascade_zero_residual,
        "automaton": st["automaton"],
        "parent_adjacent_gap_correlation": parent_pair_cov,
        "chain_order_census": naive_by_c,
        "mgf_and_markov2": mgf_table,
        "markov2_norm_ok": markov2_norm_ok,
        "mgf_ceilings": {
            "th075_C4_ceiling": round(th075_ub_C4, 4),
            "th075_exact_M_ceiling": round(th075_ub_exact, 4),
            "th075_C4_lt_W_strict": (th075_ub_C4 < w_strict),
            "naive_poisson_gumbel_mu_ln_open": round(gumbel_mu_ln, 4),
        },
        "m4_farey": {
            "w_orth_zero_dc_and_osc_ok": w_orth_zero_dc_ok,
            "delta_min": frac_dict(delta_min, 8),
            "delta_min_times_W_strict": frac_dict(delta_min * w_strict, 6),
            "overtone_gt_one_sixth": (delta_min * w_strict > Fraction(1, 6)),
            "W_plus_inv_delta_min": w_strict + p_prev * p_n,
            "mv_ratio_to_W_strict": frac_dict(Fraction(w_strict + p_prev * p_n, w_strict), 6),
            "mv_lt_7W": (w_strict + p_prev * p_n < 7 * w_strict),
            "B1_linear_bound": frac_dict(b1_linear, 6),
            "B1_over_W_strict": frac_dict(b1_linear / w_strict, 6),
            "linear_void_impossible": (b1_linear < w_strict),
        },
    }


def verify_witness_native_eft(
    k_void: int,
    sub_gaps: Sequence[int],
    p_n: int,
    active_primes: Sequence[int],
    period_prev: int,
    receipts: Dict[str, int],
) -> Dict[str, Any]:
    """Verify a twin void witness via `inv_flicker_prime_bank_prod`, `b_pulse_z`,
    `#010/#013` `wave_shear_quotient_witness`, `#163` `lifted_quotient_shear`, & `#084` `omc_defect`.
    """
    primes_prev = [q for q in active_primes if q < p_n]
    full_bank = [2, 3] + list(active_primes)
    prev_bank = [2, 3] + primes_prev
    K0 = k_void - 1
    step = sum(sub_gaps)

    def is_open_bank(k_val: int, bank: Sequence[int]) -> bool:
        k_lift = k_val + period_prev * p_n if k_val <= p_n else k_val
        a = 6 * k_lift - 1
        b = 6 * k_lift + 1
        receipts["inv_flicker_bank_calls"] += 2
        return (
            inv_flicker_prime_bank_prod(bank, a) == 1
            and inv_flicker_prime_bank_prod(bank, b) == 1
        )

    left_open = is_open_bank(K0, full_bank)
    right_open = is_open_bank(K0 + step, full_bank)

    struck_offsets = set()
    cur = 0
    for g in sub_gaps[:-1]:
        cur += g
        struck_offsets.add(cur)

    all_interior_blocked = True
    all_struck_exact_pn_only = True
    for off in range(1, step):
        k_cur = K0 + off
        open_full = is_open_bank(k_cur, full_bank)
        if open_full:
            all_interior_blocked = False
            break
        if off in struck_offsets:
            open_prev = is_open_bank(k_cur, prev_bank)
            hit_pn = (b_pulse_z(6 * k_cur - 1, p_n) + b_pulse_z(6 * k_cur + 1, p_n)) >= 1
            receipts["b_pulse_z_calls"] += 2
            if (not open_prev) or (not hit_pn):
                all_struck_exact_pn_only = False
                break
        else:
            open_prev = is_open_bank(k_cur, prev_bank)
            if open_prev:
                all_struck_exact_pn_only = False
                break

    # Non-tautological #010/#013 + #163 + #084 carrier checks on anchor K0
    ws = wave_shear_quotient_witness(period_prev, p_n, K0)
    receipts["wave_shear_witness_calls"] += 1
    ws_ok = (period_prev * ws["t_wave"] + ws["r_slot"] == K0) and (
        p_n * ws["u_cof"] + ws["rem"] == K0
    )
    q_pd, r_pd = lifted_quotient_shear(K0, period_prev, p_n)
    receipts["lifted_quotient_shear_calls"] += 1
    lqs_ok = (q_pd * (period_prev * p_n) + r_pd == K0) and (r_pd == K0 % (period_prev * p_n))
    def_m = omc_defect(6 * K0 + 1, p_n)
    receipts["omc_defect_calls"] += 1
    omc_ok = (6 * K0 + 1 + def_m) % p_n == 0

    return {
        "p_n": p_n,
        "k_void": k_void,
        "step": step,
        "J": step - 1,
        "c_order": len(sub_gaps) - 1,
        "sub_gaps": list(sub_gaps),
        "left_open": left_open,
        "right_open": right_open,
        "all_interior_blocked": all_interior_blocked,
        "all_struck_exact_pn_only": all_struck_exact_pn_only,
        "wave_shear_010_013_ok": ws_ok,
        "lifted_shear_163_ok": lqs_ok,
        "omc_defect_084_ok": omc_ok,
        "verified": (
            left_open
            and right_open
            and all_interior_blocked
            and all_struck_exact_pn_only
            and ws_ok
            and lqs_ok
            and omc_ok
        ),
    }


def pure_python_small_census(p_n: int, active_primes: Sequence[int], receipts: Dict[str, int]) -> Dict[str, Any]:
    """Independent pure-Python `inv_flicker_prime_bank_prod` full-period census for small primes."""
    bank = [2, 3] + list(active_primes)
    period = 1
    for q in active_primes:
        period *= q
    open_slots: List[int] = []
    for k in range(1, period + 1):
        # Shift by +period so 6*(k + period) - 1 > p_n and every p in bank is tested strictly
        k_lift = k + period
        a, b = 6 * k_lift - 1, 6 * k_lift + 1
        receipts["inv_flicker_bank_calls"] += 2
        if inv_flicker_prime_bank_prod(bank, a) == 1 and inv_flicker_prime_bank_prod(bank, b) == 1:
            open_slots.append(k)
    steps = [
        (open_slots[i + 1] - open_slots[i])
        if i + 1 < len(open_slots)
        else (period + open_slots[0] - open_slots[-1])
        for i in range(len(open_slots))
    ]
    receipts["pure_python_census_checks"] += 1
    return {
        "p_n": p_n,
        "period": period,
        "open": len(open_slots),
        "max_step": max(steps),
        "J_twin": max(steps) - 1,
        "L2": sum(d * d for d in steps),
        "L3": sum(d * d * d for d in steps),
        "L4": sum(d * d * d * d for d in steps),
    }


def prove_mod5_primary_arc_extinction(space: EFTSpace, receipts: Dict[str, int]) -> Dict[str, Any]:
    """Unified Mod-5 x Mod-7 (`mod 210`) Multi-Order Arc Extinction Theorem across all
    48 coprime classes mod 210 and all 1,225 Space #1 primes `11 <= p <= 9,973`
    (preserving all Pass 1 Mod-5 fields).
    """
    open_mod5 = (0, 2, 3)
    open_mod7 = (0, 2, 3, 4, 5)
    open_set5 = set(open_mod5)
    open_set7 = set(open_mod7)

    def word_admissible_starts(word: Sequence[int], mod: int, oset: set[int]) -> List[int]:
        starts: List[int] = []
        for x in sorted(oset):
            cur = x
            ok = True
            for step_v in word:
                cur = (cur + step_v) % mod
                if cur not in oset:
                    ok = False
                    break
            if ok:
                starts.append(x)
        return starts

    # Pass 1 Mod-30 table (preserved verbatim + extended with (0,0), c=4, c=5)
    class_table: List[Dict[str, Any]] = []
    forbidden_classes: List[int] = []
    allowed_classes: List[int] = []
    z00_forb_r30: List[int] = []
    c5_forb_r30: List[int] = []
    bab_forb_r30: List[int] = []

    for r30 in (1, 7, 11, 13, 17, 19, 23, 29):
        a5 = ((r30 - 1) // 3) % 5 if (r30 % 6 == 1) else ((r30 + 1) // 3) % 5
        b5 = (r30 - a5) % 5
        ab_s = word_admissible_starts((a5, b5), 5, open_set5)
        ba_s = word_admissible_starts((b5, a5), 5, open_set5)
        zz_s = word_admissible_starts((r30 % 5, r30 % 5), 5, open_set5)
        aba_s = word_admissible_starts((a5, b5, a5), 5, open_set5)
        bab_s = word_admissible_starts((b5, a5, b5), 5, open_set5)
        abab_s = word_admissible_starts((a5, b5, a5, b5), 5, open_set5)
        baba_s = word_admissible_starts((b5, a5, b5, a5), 5, open_set5)

        is_forb = (len(ab_s) == 0) and (len(ba_s) == 0)
        if is_forb:
            forbidden_classes.append(r30)
        else:
            allowed_classes.append(r30)
        if len(zz_s) == 0:
            z00_forb_r30.append(r30)
        if len(bab_s) == 0:
            bab_forb_r30.append(r30)
        if (len(abab_s) == 0) and (len(baba_s) == 0):
            c5_forb_r30.append(r30)
        class_table.append(
            {
                "p_mod_30": r30,
                "a_p_mod_5": a5,
                "b_p_mod_5": b5,
                "valid_ab_starts_mod_5": ab_s,
                "valid_ba_starts_mod_5": ba_s,
                "primary_c3_forbidden_mod_5": is_forb,
                "z00_forbidden_mod_5": (len(zz_s) == 0),
                "aba_allowed_mod_5": (len(aba_s) > 0),
                "bab_allowed_mod_5": (len(bab_s) > 0),
                "primary_c5_forbidden_mod_5": (len(abab_s) == 0 and len(baba_s) == 0),
            }
        )

    # Mod-42 (12 classes) audit: honestly record 0/12 c=3 extinction & 4/12 aba extinction
    r42_classes = [r for r in range(1, 42) if exact_common_divisor(r, 42) == 1]
    r42_aba_forb: List[int] = []
    r42_c3_forb: List[int] = []
    for r42 in r42_classes:
        a7 = ((r42 - 1) // 3) % 7 if (r42 % 6 == 1) else ((r42 + 1) // 3) % 7
        b7 = (r42 - a7) % 7
        if not word_admissible_starts((a7, b7), 7, open_set7) and not word_admissible_starts((b7, a7), 7, open_set7):
            r42_c3_forb.append(r42)
        if not word_admissible_starts((a7, b7, a7), 7, open_set7):
            r42_aba_forb.append(r42)

    # Full 48-class mod 210 (`mod 30 x mod 42`) joint extinction census
    inv3_mod35 = 12  # 3 * 12 = 36 == 1 (mod 35)
    mod210_rows: List[Dict[str, Any]] = []
    c3_m5_r210: List[int] = []
    c3_joint_r210: List[int] = []
    z00_m5_r210: List[int] = []
    c4_m5_r210: List[int] = []
    c4_joint_r210: List[int] = []
    c4_extra_joint_r210: List[int] = []
    c5_m5_r210: List[int] = []
    c5_joint_r210: List[int] = []

    for r210 in range(1, 210):
        if exact_common_divisor(r210, 210) != 1:
            continue
        receipts["mod210_arc_extinction_checks"] += 1
        a35 = (((r210 - 1) if (r210 % 6 == 1) else (r210 + 1)) * inv3_mod35) % 35
        b35 = (r210 - a35) % 35
        a5, b5 = a35 % 5, b35 % 5
        a7, b7 = a35 % 7, b35 % 7

        ab5 = len(word_admissible_starts((a5, b5), 5, open_set5)) > 0
        ba5 = len(word_admissible_starts((b5, a5), 5, open_set5)) > 0
        ab7 = len(word_admissible_starts((a7, b7), 7, open_set7)) > 0
        ba7 = len(word_admissible_starts((b7, a7), 7, open_set7)) > 0
        zz5 = len(word_admissible_starts((r210 % 5, r210 % 5), 5, open_set5)) > 0
        zz7 = len(word_admissible_starts((r210 % 7, r210 % 7), 7, open_set7)) > 0
        aba5 = len(word_admissible_starts((a5, b5, a5), 5, open_set5)) > 0
        bab5 = len(word_admissible_starts((b5, a5, b5), 5, open_set5)) > 0
        aba7 = len(word_admissible_starts((a7, b7, a7), 7, open_set7)) > 0
        bab7 = len(word_admissible_starts((b7, a7, b7), 7, open_set7)) > 0
        abab5 = len(word_admissible_starts((a5, b5, a5, b5), 5, open_set5)) > 0
        baba5 = len(word_admissible_starts((b5, a5, b5, a5), 5, open_set5)) > 0
        abab7 = len(word_admissible_starts((a7, b7, a7, b7), 7, open_set7)) > 0
        baba7 = len(word_admissible_starts((b7, a7, b7, a7), 7, open_set7)) > 0

        dead_c3_m5 = not (ab5 or ba5)
        dead_c3_j = not ((ab5 and ab7) or (ba5 and ba7))
        dead_z00_m5 = not zz5
        dead_c4_m5 = not (aba5 or bab5)
        dead_c4_j = not ((aba5 and aba7) or (bab5 and bab7))
        dead_c5_m5 = not (abab5 or baba5)
        dead_c5_j = not ((abab5 and abab7) or (baba5 and baba7))

        if dead_c3_m5:
            c3_m5_r210.append(r210)
        if dead_c3_j:
            c3_joint_r210.append(r210)
        if dead_z00_m5:
            z00_m5_r210.append(r210)
        if dead_c4_m5:
            c4_m5_r210.append(r210)
        if dead_c4_j:
            c4_joint_r210.append(r210)
        if dead_c4_j and not dead_c4_m5:
            c4_extra_joint_r210.append(r210)
        if dead_c5_m5:
            c5_m5_r210.append(r210)
        if dead_c5_j:
            c5_joint_r210.append(r210)

        mod210_rows.append(
            {
                "r210": r210,
                "r30": r210 % 30,
                "r42": r210 % 42,
                "dead_c3_mod5": dead_c3_m5,
                "dead_z00_mod5": dead_z00_m5,
                "dead_c4_mod5": dead_c4_m5,
                "dead_c4_joint": dead_c4_j,
                "dead_c5_mod5": dead_c5_m5,
                "dead_c5_joint": dead_c5_j,
            }
        )

    # Space #1 sweep across [7, 9973] (1,226 primes) and [11, 9973] (1,225 coprime-to-210 primes)
    primes_s1 = [p for p in space.primes_in_range(7, 9973)]
    primes_11_9973 = [p for p in primes_s1 if p >= 11]
    receipts["space1_prime_bank_reads"] += len(primes_s1)

    forb_set = set(forbidden_classes)
    n_forb = sum(1 for p in primes_s1 if (p % 30) in forb_set)
    c3_j_set = set(c3_joint_r210)
    z00_set = set(z00_m5_r210)
    c4_m5_set = set(c4_m5_r210)
    c4_j_set = set(c4_joint_r210)
    c5_m5_set = set(c5_m5_r210)
    c5_j_set = set(c5_joint_r210)

    n11 = len(primes_11_9973)
    s1_c3_cnt = sum(1 for p in primes_11_9973 if (p % 210) in c3_j_set)
    s1_z00_cnt = sum(1 for p in primes_11_9973 if (p % 210) in z00_set)
    s1_c4_m5_cnt = sum(1 for p in primes_11_9973 if (p % 210) in c4_m5_set)
    s1_c4_j_cnt = sum(1 for p in primes_11_9973 if (p % 210) in c4_j_set)
    s1_c5_m5_cnt = sum(1 for p in primes_11_9973 if (p % 210) in c5_m5_set)
    s1_c5_j_cnt = sum(1 for p in primes_11_9973 if (p % 210) in c5_j_set)

    # Explicit CRT verification for 181 vs 121 (r30=1, r42=13 -> 181 mod 210; 121 mod 42 == 37)
    crt_check_181_vs_121 = {
        "r30_1_and_r42_13_exact_crt_mod210": 181,
        "181_mod30_and_mod42": [181 % 30, 181 % 42],
        "181_dead_c4_joint": (181 in c4_j_set),
        "121_mod30_and_mod42": [121 % 30, 121 % 42],
        "121_aba_starts_mod7": word_admissible_starts((5, 4, 5), 7, open_set7),
        "121_dead_c4_joint": (121 in c4_j_set),
        "note": "Exact CRT of r30 in {1,29} (bab=0 mod 5) x r42 in {13,17,25,29} (aba=0 mod 7) is {29, 59, 151, 181} mod 210 (4/48 extra -> 28/48 = 7/12 = 58.33%). Note 121 = 11^2 has 121 mod 42 = 37 (not 13) with admissible mod-7 (a,b,a) start 0->5->2->0.",
    }

    # Exact TWIN-SEAM-C MGF ceiling (4/3)*mu_n*ln(4*open_n) < W_twin_strict across Space #1
    log_open = 0.0
    mu_float = 1.0
    all_ge19_below_w = True
    worst_ratio_ge19 = 0.0
    worst_p_ge19 = 0
    for idx_p, p in enumerate(primes_s1):
        if p == 7:
            log_open = math.log(3.0) + math.log(5.0)
            mu_float = (5.0 / 3.0) * (7.0 / 5.0)
        else:
            log_open += math.log(float(p - 2))
            mu_float *= float(p) / float(p - 2)
        if idx_p + 1 < len(primes_s1) and p >= 19:
            p_next = primes_s1[idx_p + 1]
            _, _, w_strict, _ = twin_window_bounds(p, p_next)
            ub = (4.0 / 3.0) * mu_float * (math.log(4.0) + log_open)
            ratio = ub / w_strict
            if ratio > worst_ratio_ge19:
                worst_ratio_ge19 = ratio
                worst_p_ge19 = p
            if ub >= w_strict:
                all_ge19_below_w = False

    frontier_forecast = [
        {
            "p": pf,
            "r30": pf % 30,
            "r42": pf % 42,
            "r210": pf % 210,
            "c3_primary_extinct_mod5": ((pf % 210) in c3_j_set),
            "z00_extinct_mod5": ((pf % 210) in z00_set),
            "c4_primary_extinct_joint": ((pf % 210) in c4_j_set),
            "c5_primary_extinct_joint": ((pf % 210) in c5_j_set),
        }
        for pf in (29, 31, 37, 41, 43, 47, 53, 59)
    ]

    return {
        "theorem": "Unified Mod-5 x Mod-7 (mod 210) Multi-Order Arc Extinction Theorem: "
        "Mod-5 kills 50% (24/48) of primary c=3 and 50% (24/48) of (0,0) double full-period hops "
        "(certifying W_3^{0,0}(41)=0); Mod-7 adds 0/12 extra primary c=3 extinctions but lifts "
        "primary c=4 extinction from 50% (24/48) to 58.33% (28/48 = 7/12) via r210 in {29, 59, 151, 181}, "
        "and lifts primary c=5 extinction from 75% (36/48) to 87.50% (42/48 = 7/8).",
        "forbidden_classes_mod_30": forbidden_classes,
        "allowed_classes_mod_30": allowed_classes,
        "class_table": class_table,
        "space1_primes_7_to_9973_count": len(primes_s1),
        "space1_forbidden_count": n_forb,
        "space1_forbidden_fraction": round(n_forb / len(primes_s1), 6),
        "p41_in_forbidden_class": ((41 % 30) in forb_set),
        "space1_twin_seam_c_all_p_ge_19_below_W_strict": all_ge19_below_w,
        "space1_worst_ratio_p_ge_19": round(worst_ratio_ge19, 6),
        "space1_worst_p_ge_19": worst_p_ge19,
        "mod_210_unified_extinction": {
            "coprime_classes_mod210": len(mod210_rows),
            "mod7_c3_extra_extinction_out_of_12": len(r42_c3_forb),
            "mod7_aba_forbidden_r42": r42_aba_forb,
            "mod5_bab_forbidden_r30": bab_forb_r30,
            "mod5_z00_forbidden_r30": z00_forb_r30,
            "mod5_c5_forbidden_r30": c5_forb_r30,
            "density_c3_primary_mod5": frac_dict(Fraction(len(c3_m5_r210), 48), 6),
            "density_c3_primary_joint": frac_dict(Fraction(len(c3_joint_r210), 48), 6),
            "density_z00_mod5": frac_dict(Fraction(len(z00_m5_r210), 48), 6),
            "density_c4_primary_mod5": frac_dict(Fraction(len(c4_m5_r210), 48), 6),
            "density_c4_primary_joint": frac_dict(Fraction(len(c4_joint_r210), 48), 6),
            "c4_extra_joint_classes_mod210": c4_extra_joint_r210,
            "crt_verification_181_vs_121": crt_check_181_vs_121,
            "density_c5_primary_mod5": frac_dict(Fraction(len(c5_m5_r210), 48), 6),
            "density_c5_primary_joint": frac_dict(Fraction(len(c5_joint_r210), 48), 6),
            "space1_primes_11_to_9973_count": n11,
            "space1_11_to_9973_counts": {
                "c3_primary_extinct": {"count": s1_c3_cnt, "fraction": round(s1_c3_cnt / n11, 6)},
                "z00_extinct_mod5": {"count": s1_z00_cnt, "fraction": round(s1_z00_cnt / n11, 6)},
                "c4_primary_extinct_mod5": {"count": s1_c4_m5_cnt, "fraction": round(s1_c4_m5_cnt / n11, 6)},
                "c4_primary_extinct_joint_mod210": {"count": s1_c4_j_cnt, "fraction": round(s1_c4_j_cnt / n11, 6)},
                "c5_primary_extinct_mod5": {"count": s1_c5_m5_cnt, "fraction": round(s1_c5_m5_cnt / n11, 6)},
                "c5_primary_extinct_joint_mod210": {"count": s1_c5_j_cnt, "fraction": round(s1_c5_j_cnt / n11, 6)},
            },
            "three_prime_forbidden_frontier_41_43_47_all_extinct": all(
                (pf % 210) in c3_j_set for pf in (41, 43, 47)
            ),
            "frontier_forecast_p29_to_p59": frontier_forecast,
            "mod210_class_summary_count": len(mod210_rows),
        },
    }


def run_ptolemaic_eft_off_controls(
    p37_stats: Dict[str, Any],
    p41_stats: Dict[str, Any],
    receipts: Dict[str, int],
) -> Dict[str, Any]:
    """Paired EFT-OFF Ptolemaic low-LCM blocking controls (strictly lower density, yet catastrophic walls)."""

    def eval_wave(channels: Sequence[Tuple[int, Sequence[int]]]) -> Dict[str, Any]:
        period = 1
        total_density = Fraction(0)
        for m, res_list in channels:
            period = exact_common_multiple(period, m)
            receipts["exact_common_multiple_calls"] += 1
            total_density += Fraction(len(res_list), m)
        open_k = []
        for k in range(period):
            blocked = False
            for m, res_list in channels:
                if (k % m) in res_list:
                    blocked = True
                    break
            if not blocked:
                open_k.append(k)
        if not open_k:
            max_void: Any = "INFINITE_WALL"
        else:
            gaps = [
                (open_k[i + 1] - open_k[i])
                if i + 1 < len(open_k)
                else (period + open_k[0] - open_k[-1])
                for i in range(len(open_k))
            ]
            max_void = max(gaps) - 1
        receipts["eft_off_ptolemaic_controls"] += 1
        return {
            "lcm_period": period,
            "open_slots": len(open_k),
            "total_strike_density": frac_dict(total_density, 6),
            "J_off_max_void": max_void,
        }

    # Exact EFT-ON total strike density sum_{5 <= q <= p_n} 2/q
    dens_37 = sum((Fraction(2, q) for q in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37)), Fraction(0))
    dens_41 = dens_37 + Fraction(2, 41)

    # Control 1: Dyadic octave lcm = 64 (10 channels covering all 64 residues at density 1.09375 < 1.56757!)
    dyadic_64 = eval_wave(
        [
            (4, [0]),
            (4, [1]),
            (8, [2]),
            (8, [3]),
            (16, [6]),
            (16, [7]),
            (32, [14, 15]),
            (32, [30, 31]),
            (64, [22, 23, 54, 55]),
            (64, [38, 39, 46, 47]),
        ]
    )
    # Wait: verify exact 100% cover on lcm=64 via clean dyadic partition (1/2 + 1/4 + 1/8 + 1/16 + 1/32 + 1/64 + 1/64 = 1.00!)
    dyadic_64_clean = eval_wave(
        [
            (2, [0]),
            (4, [1]),
            (8, [3]),
            (16, [7]),
            (32, [15]),
            (64, [31]),
            (64, [63]),
        ]
    )
    # Control 2: 3-smooth lcm = 864 leaving sparse open slots with void J_off = 311 > W_twin_strict(41) = 300
    # Construct 3-smooth wave on mod 864 with density < dens_41 (= 1.5676) yet J_off > 300!
    # Block all residues in [1, 311] via low-LCM powers of 2 and 3? Even cleaner: check modular wave
    # covering 864 except k in {0, 432} -> wait, simpler: block mod 3 (1,2), mod 4 (1,2,3), mod 9...
    # Check standard 3-smooth lcm = 864 wave: leave open only k == 0, 288, 576 (J_off = 287) vs
    # leave open only k == 0, 432 (J_off = 431 > 301 = W_twin(41)!) using 3-smooth moduli <= 432:
    # mod 2: [1] (1/2), mod 4: [2] (1/4), mod 8: [4] (1/8), mod 16: [8] (1/16),
    # mod 3: [1, 2] (2/3) -> leaves only k == 0 (mod 48); then mod 9: [3, 6] -> leaves k == 0 (mod 144);
    # then mod 27: [9, 18] -> leaves k == 0 (mod 432)! Total density = 1/2+1/4+1/8+1/16+2/3+2/9+2/27 = 1.90 > 1.57.
    # To keep density STRICTLY BELOW dens_41 = 1.5676:
    # mod 2:[1] (0.50), mod 4:[2] (0.25), mod 8:[4] (0.125), mod 16:[8] (0.0625),
    # mod 3:[1] (0.3333), mod 9:[2, 5, 8] -> no, mod 3:[1,2] is 0.667.
    # Use mod 3:[1](1/3), mod 6:[2](1/6), mod 9:[3,6](2/9), mod 12:[4,8](1/6), mod 18:[6,12](1/9),
    # Wait: simpler! 2-smooth + 3-smooth covering all but {0, 324, 648} on lcm=972?
    # Let's use lcm = 648 with 2-pair-per-modulus style:
    # Actually: mod 2:[1] (0.5), mod 4:[2] (0.25), mod 8:[4] (0.125), mod 16:[8] (0.0625), mod 32:[16] (0.03125),
    # mod 64:[32] (0.015625), mod 128:[64] (0.0078125), mod 256:[128] (0.00390625), mod 512:[256] (0.001953125)!
    # Total density = 1 - 1/512 = 0.998047 << 1.56757 (and << 1.51879 at p=37!), open = {0} mod 512 -> J_off = 511 >> 301!!
    smooth_512 = eval_wave(
        [
            (2, [1]),
            (4, [2]),
            (8, [4]),
            (16, [8]),
            (32, [16]),
            (64, [32]),
            (128, [64]),
            (256, [128]),
            (512, [256]),
        ]
    )
    _ = dyadic_64
    return {
        "eft_on_p37_density": frac_dict(dens_37, 6),
        "eft_on_p41_density": frac_dict(dens_41, 6),
        "eft_on_p37_J": p37_stats["J_twin"],
        "eft_on_p41_J": p41_stats["J_twin"],
        "eft_on_p41_W_strict": p41_stats["W_twin_strict"],
        "control_1_dyadic_lcm64_full_wall": dyadic_64_clean,
        "control_2_dyadic_lcm512_sparse_wall": smooth_512,
        "control_1_beats_off": (
            dyadic_64_clean["open_slots"] == 0
            and Fraction(dyadic_64_clean["total_strike_density"]["num"], dyadic_64_clean["total_strike_density"]["den"])
            < dens_37
        ),
        "control_2_beats_off": (
            isinstance(smooth_512["J_off_max_void"], int)
            and smooth_512["J_off_max_void"] > p41_stats["W_twin_floor_formula"]
            and Fraction(smooth_512["total_strike_density"]["num"], smooth_512["total_strike_density"]["den"])
            < dens_37
        ),
    }


def main() -> int:
    t0 = time.perf_counter()
    receipts: Dict[str, int] = {
        "cpp_crt163_2stage_runs": 0,
        "crt163_base_slots_scanned": 0,
        "crt163_total_slots_certified": 0,
        "pure_python_census_checks": 0,
        "inv_flicker_bank_calls": 0,
        "b_pulse_z_calls": 0,
        "w_orth_calls": 0,
        "wave_shear_witness_calls": 0,
        "lifted_quotient_shear_calls": 0,
        "omc_defect_calls": 0,
        "burau_engine_calls": 0,
        "flicker_engine_calls": 0,
        "exact_common_divisor_calls": 0,
        "exact_common_multiple_calls": 0,
        "mod_inv_prime_calls": 0,
        "m4_farey_audits": 0,
        "exact_rational_moment_checks": 0,
        "tier1_closed_form_mgf_checks": 0,
        "pair_hist_covariance_checks": 0,
        "mod210_arc_extinction_checks": 0,
        "eft_off_ptolemaic_controls": 0,
        "space1_prime_bank_reads": 0,
    }
    failures: List[str] = []

    cpp_sha256 = ensure_cpp_binary()
    space = EFTSpace()
    burau = ShadowWaveBurauEngine(space)
    flicker = FlickerEngine(space)

    # -----------------------------------------------------------------------
    # 0. Internal Consistency & Pure-Python Anchor Checks (p = 7, 11, 13, 17)
    # -----------------------------------------------------------------------
    small_py_checks: Dict[int, Dict[str, Any]] = {}
    for p_small, active_s in [
        (7, [5, 7]),
        (11, [5, 7, 11]),
        (13, [5, 7, 11, 13]),
        (17, [5, 7, 11, 13, 17]),
    ]:
        small_py_checks[p_small] = pure_python_small_census(p_small, active_s, receipts)

    # Native #049 / #052 / #163 / #039 kernel sanity checks on Space #1
    b_win = burau.burau_gap_energy_window(5, 2000)
    b_cross = burau.burau_crossing_energy_drop(11, 19, 31, 47)
    tdm_41 = burau.tdm_odd_slot_phases(41, 120)
    shear_41 = flicker.lifted_shear_cancellation_probe([6 * k + 1 for k in range(1, 300)], 37, 41)
    bisect_41 = flicker.anchored_prefix_tail_bisection(
        a=1,
        H=37,
        period_A=41,
        t_waves=4,
        r_rem=19,
        periodic_fn=lambda k: inv_flicker_z(6 * (k + 41) - 1, 41) * inv_flicker_z(6 * (k + 41) + 1, 41),
    )
    receipts["burau_engine_calls"] += 3
    receipts["flicker_engine_calls"] += 2
    if not (b_win["telescope_exact"] and b_win["generating_identity_exact"] and b_cross["exact_match"] and tdm_41["stepping_law_exact"] and shear_41["all_identities_exact"] and bisect_41["exact_match"]):
        failures.append("Native Space #1 Burau/Flicker/TDM/Bisection invariant check failed")

    # Verify +/-6^{-1} mod p arithmetic via native mod_inv_prime & exact_common_divisor
    arc_checks_ok = True
    for p in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        g_check = exact_common_divisor(6, p)
        receipts["exact_common_divisor_calls"] += 1
        inv6 = mod_inv_prime(6, p)
        receipts["mod_inv_prime_calls"] += 1
        m_p = (p + 1) // 6
        if g_check != 1 or inv6 not in (m_p, p - m_p):
            arc_checks_ok = False
    if not arc_checks_ok:
        failures.append("Native +/-6^{-1} mod p residue verification failed")

    # -----------------------------------------------------------------------
    # 1. Execute Full 10-Transition Ladder (p = 7..41) via 2-Stage Joint #163 CRT
    # -----------------------------------------------------------------------
    # Small anchor ladder p = 5->7..13->17 (< 2 ms total, gives exact pair_hist_A for p=5..13!)
    r_5_7 = run_cpp(["2stage", "5", "7", "2", "2", "1"], receipts)
    r_7_11 = run_cpp(["2stage", "7", "11", "4", "4", "3"], receipts)
    r_11_13 = run_cpp(["2stage", "11", "13", "6", "6", "4"], receipts)
    r_13_17 = run_cpp(["2stage", "13", "17", "10", "10", "6"], receipts)
    # Q1: (17, 19) [plus --force-wheel parity], (19, 23), (23, 29)
    r_17_19 = run_cpp(["2stage", "17", "19", "14", "16", "9"], receipts)
    r_17_19_wheel = run_cpp(["2stage", "17", "19", "14", "16", "9", "--force-wheel"], receipts)
    r_19_23 = run_cpp(["2stage", "19", "23", "20", "22", "13"], receipts)
    r_23_29 = run_cpp(["2stage", "23", "29", "28", "30", "17"], receipts)
    # Q2: (29, 31), (31, 37)
    r_29_31 = run_cpp(["2stage", "29", "31", "36", "38", "22"], receipts)
    r_31_37 = run_cpp(["2stage", "31", "37", "48", "52", "29"], receipts)
    # Q3 (NEW FRONTIER): (37, 41) — ALL 50.71T slots + exact 37->41 tail & Z_41-edge lift (D_cut_half=44)!
    r_37_41 = run_cpp(["2stage", "37", "41", "58", "60", "44"], receipts)

    all_cpp_runs = (
        r_5_7,
        r_7_11,
        r_11_13,
        r_13_17,
        r_17_19,
        r_17_19_wheel,
        r_19_23,
        r_23_29,
        r_29_31,
        r_31_37,
        r_37_41,
    )
    for res_run in all_cpp_runs:
        receipts["crt163_base_slots_scanned"] += int(res_run["open_base_verified"])
        receipts["crt163_total_slots_certified"] += int(res_run["stage_B"]["period_k"])

    # Verify direct vs wheel parity on (17, 19)
    wheel_parity_ok = (
        r_17_19["stage_A"] == r_17_19_wheel["stage_A"]
        and r_17_19["stage_B"] == r_17_19_wheel["stage_B"]
        and r_17_19["pair_hist_A"] == r_17_19_wheel["pair_hist_A"]
    )
    if not wheel_parity_ok:
        failures.append("Bit-wheel vs direct parity mismatch on (17, 19)")

    # Verify pure-Python p=7,11,13,17 exact parity vs C++ stages
    py_parity_map: Dict[int, bool] = {}
    for p_chk, st_chk in [
        (7, r_5_7["stage_B"]),
        (11, r_7_11["stage_B"]),
        (13, r_11_13["stage_B"]),
        (17, r_17_19["stage_A"]),
    ]:
        py_ref = small_py_checks[p_chk]
        ok_p = (
            int(st_chk["period_k"]) == py_ref["period"]
            and int(st_chk["open_k"]) == py_ref["open"]
            and st_chk["J_twin"] == py_ref["J_twin"]
            and int(st_chk["L2"]) == py_ref["L2"]
            and int(st_chk["L3"]) == py_ref["L3"]
            and int(st_chk["L4"]) == py_ref["L4"]
        )
        py_parity_map[p_chk] = ok_p
        if not ok_p:
            failures.append(f"Pure-Python p={p_chk} parity mismatch")
    py17_parity_ok = py_parity_map[17]

    # Verify Stage-2 vs Stage-1 internal 2-stage self-consistency on ALL 9 primes p = 7..37!
    stage_overlap_checks: Dict[str, bool] = {}
    for pn_ov, s_as_B, s_as_A in [
        (7, r_5_7["stage_B"], r_7_11["stage_A"]),
        (11, r_7_11["stage_B"], r_11_13["stage_A"]),
        (13, r_11_13["stage_B"], r_13_17["stage_A"]),
        (17, r_13_17["stage_B"], r_17_19["stage_A"]),
        (19, r_17_19["stage_B"], r_19_23["stage_A"]),
        (23, r_19_23["stage_B"], r_23_29["stage_A"]),
        (29, r_23_29["stage_B"], r_29_31["stage_A"]),
        (31, r_29_31["stage_B"], r_31_37["stage_A"]),
        (37, r_31_37["stage_B"], r_37_41["stage_A"]),
    ]:
        ok_ov = (s_as_B == s_as_A)
        stage_overlap_checks[f"p{pn_ov}_stage2_eq_stage1"] = ok_ov
        if not ok_ov:
            failures.append(f"Stage-2 vs Stage-1 internal mismatch at p={pn_ov}")

    # Collect canonical raw stages + exact zero-cost parent pair_hist_A for p = 7..41
    raw_stages: Dict[int, Dict[str, Any]] = {
        5: r_5_7["stage_A"],
        7: r_5_7["stage_B"],
        11: r_7_11["stage_B"],
        13: r_11_13["stage_B"],
        17: r_13_17["stage_B"],
        19: r_17_19["stage_B"],
        23: r_19_23["stage_B"],
        29: r_23_29["stage_B"],
        31: r_29_31["stage_B"],
        37: r_31_37["stage_B"],
        41: r_37_41["stage_B"],
    }
    pair_hist_parent_by_pn: Dict[int, List[List[int]]] = {
        7: r_5_7["pair_hist_A"],
        11: r_7_11["pair_hist_A"],
        13: r_11_13["pair_hist_A"],
        17: r_13_17["pair_hist_A"],
        19: r_17_19["pair_hist_A"],
        23: r_19_23["pair_hist_A"],
        29: r_23_29["pair_hist_A"],
        31: r_29_31["pair_hist_A"],
        37: r_31_37["pair_hist_A"],
        41: r_37_41["pair_hist_A"],
    }

    # -----------------------------------------------------------------------
    # 2. Analyze Full Ladder p = 7..41 (10 Primes x 4 Theta = 40/40 Cells)
    # -----------------------------------------------------------------------
    analyzed: Dict[int, Dict[str, Any]] = {}
    mgf_40_40_all_strict = True
    tier1_40_40_rspan_lt_1 = True
    tier1_40_40_zero_resid = True
    tier1_40_40_tilt_ok = True
    tier2_40_40_neg_cov = True
    tier2_40_40_c1_parity = True
    p11_zero_arc_cov_exact = True

    for idx_i in range(1, 11):  # PRIMES_TO_43[1..10] = 7, 11, 13, 17, 19, 23, 29, 31, 37, 41
        p_prev = PRIMES_TO_43[idx_i - 1]
        p_n = PRIMES_TO_43[idx_i]
        p_next = PRIMES_TO_43[idx_i + 1]
        active = list(PRIMES_TO_43[: idx_i + 1])
        an = analyze_stage(
            raw_stages[p_prev],
            raw_stages[p_n],
            p_next,
            active,
            burau,
            receipts,
            pair_hist_prev=pair_hist_parent_by_pn[p_n],
        )
        analyzed[p_n] = an
        for th_key in ("theta_0_50", "theta_0_75", "theta_0_90", "theta_1_00"):
            cell = an["mgf_and_markov2"][th_key]
            t1 = cell["tier1_closed_form"]
            t2 = cell["tier2_pair_hist_covariance"]
            if not (cell["M_ON_lt_M_Markov2"] and cell["M_Markov2_lt_M_indep"] and cell["M_ON_lt_M_indep"]):
                mgf_40_40_all_strict = False
            if not t1["R_span_lt_1"]:
                tier1_40_40_rspan_lt_1 = False
            if not t1["closed_form_zero_residual_ok"]:
                tier1_40_40_zero_resid = False
            if not t1["tilt_closure_ok"]:
                tier1_40_40_tilt_ok = False
            if not t2["cov_exp_strictly_negative"]:
                tier2_40_40_neg_cov = False
            if not t2["c1_pair_hist_parity_ok"]:
                tier2_40_40_c1_parity = False
            if p_n == 11 and t2["exact_zero_arc_cov_identity_ok"] is not True:
                p11_zero_arc_cov_exact = False

        if not (
            all(an["conservation"].values())
            and an["lk_identities_ok"]
            and an["cascade_zero_residual"]
            and an["strike_coalescence_exact"]
            and an["markov2_norm_ok"]
            and an["parent_adjacent_gap_correlation"]["pair_count_verified"]
            and an["parent_adjacent_gap_correlation"]["strictly_negative_autocorr"]
            and an["J_lt_W_strict"]
            and an["m4_farey"]["w_orth_zero_dc_and_osc_ok"]
            and an["m4_farey"]["mv_lt_7W"]
            and an["m4_farey"]["overtone_gt_one_sixth"]
        ):
            failures.append(f"Stage analysis check failed at p={p_n}")

    if not (
        mgf_40_40_all_strict
        and tier1_40_40_rspan_lt_1
        and tier1_40_40_zero_resid
        and tier1_40_40_tilt_ok
        and tier2_40_40_neg_cov
        and tier2_40_40_c1_parity
        and p11_zero_arc_cov_exact
    ):
        failures.append("Full p=7..41 40/40 Two-Tier MGF / Tier-1 R_span / Tier-2 covariance gate failed")

    # -----------------------------------------------------------------------
    # 3. Independent Bit-Exact Cross-Check vs Bridge 4 on p = 7..37 (9/9) + p = 5
    # -----------------------------------------------------------------------
    b4_data = json.loads(BRIDGE4_RECEIPT_PATH.read_text(encoding="utf-8"))
    b4_by_p = {row["p_n"]: row for row in b4_data["pillar_1_chain_order_census_p5_to_p37"]}
    b4_crosschecks_all: Dict[str, Any] = {}
    b4_crosschecks: Dict[str, Any] = {}
    all_b4_exact = True
    all_b4_p5_to_p37_exact = True
    # Check p=5 base stage
    r5 = b4_by_p[5]
    s5 = raw_stages[5]
    p5_b4_ok = (
        int(s5["period_k"]) == r5["period_k"]
        and int(s5["open_k"]) == r5["open_k"]
        and s5["J_twin"] == r5["J_twin"]
        and int(s5["L2"]) == r5["L2_burau_E"]
        and int(s5["L3"]) == r5["L3_sum_d3"]
        and int(s5["L4"]) == r5["L4_sum_d4"]
    )
    b4_crosschecks_all["p5"] = {"base_stage_bit_exact": p5_b4_ok, "all_exact": p5_b4_ok}
    if not p5_b4_ok:
        all_b4_p5_to_p37_exact = False
        failures.append("Bridge 4 cross-check mismatch at p=5")

    for pn in (7, 11, 13, 17, 19, 23, 29, 31, 37):
        mine = analyzed[pn]
        ref = b4_by_p[pn]
        nc_ok = all(
            mine["chain_order_census"][f"c{c}"]["actual_N_c"] == ref["chain_order_census"][c]["N_c"]
            for c in range(5)
        )
        jc_ok = all(
            mine["chain_order_census"][f"c{c}"]["J_c"] == ref["chain_order_census"][c]["J_c"]
            for c in range(5)
        )
        w_ok = (mine["W_twin_strict"] == ref["W_twin"])
        moments_ok = (
            mine["L2"] == ref["L2_burau_E"]
            and mine["L3"] == ref["L3_sum_d3"]
            and mine["L4"] == ref["L4_sum_d4"]
            and mine["total_dE"] == ref["total_delta_E"]
            and mine["total_dL3"] == ref["total_delta_L3"]
            and mine["total_dL4"] == ref["total_delta_L4"]
        )
        mgf_ok = (
            abs(mine["mgf_and_markov2"]["theta_0_50"]["M_ON"] - ref["mgf_one_step_contraction"]["theta_0_50"]["M_ON"]) < 1e-7
            and abs(mine["mgf_and_markov2"]["theta_0_75"]["M_ON"] - ref["mgf_one_step_contraction"]["theta_0_75"]["M_ON"]) < 1e-7
            and abs(mine["mgf_and_markov2"]["theta_0_75"]["M_indep_one_step"] - ref["mgf_one_step_contraction"]["theta_0_75"]["M_indep_one_step"]) < 1e-7
            and abs(mine["mgf_and_markov2"]["theta_1_00"]["M_ON"] - ref["mgf_summary"]["M_1_00_at_poisson_pole_finite"]) < 1e-7
        )
        aut_ok = (
            mine["automaton"]["A_p"] == ref["parent_residue_automaton"]["A_p_short"]
            and mine["automaton"]["B_p"] == ref["parent_residue_automaton"]["B_p_long"]
            and mine["automaton"]["Z_p"] == ref["parent_residue_automaton"]["Z_p_zero"]
            and mine["automaton"]["W3_total"] == ref["parent_residue_automaton"]["W3_total"]
            and mine["automaton"]["W4_total"] == ref["parent_residue_automaton"]["W4_total"]
            and mine["automaton"]["W3_patterns"] == ref["parent_residue_automaton"]["W3_patterns"]
        )
        row_ok = nc_ok and jc_ok and w_ok and moments_ok and mgf_ok and aut_ok
        if not row_ok:
            all_b4_p5_to_p37_exact = False
            if pn >= 19:
                all_b4_exact = False
            failures.append(f"Bridge 4 cross-check mismatch at p={pn}")
        rec_b4 = {
            "N_c_bit_exact": nc_ok,
            "J_c_bit_exact": jc_ok,
            "W_twin_strict_exact": w_ok,
            "L2_L3_L4_dE_bit_exact": moments_ok,
            "MGF_bit_exact": mgf_ok,
            "automaton_bit_exact": aut_ok,
            "all_exact": row_ok,
        }
        b4_crosschecks_all[f"p{pn}"] = rec_b4
        if pn >= 19:
            b4_crosschecks[f"p{pn}"] = rec_b4

    # -----------------------------------------------------------------------
    # 4. Native EFT Primorial Witness Verification on All Champions (p = 19..41)
    # -----------------------------------------------------------------------
    witness_audits: List[Dict[str, Any]] = []
    for idx_i in range(5, 11):
        p_n = PRIMES_TO_43[idx_i]
        active = list(PRIMES_TO_43[: idx_i + 1])
        an = analyzed[p_n]
        P_prev = an["period_prev"]
        # Audit global champion + every nonempty c >= 2 champion (and c=1 at p=41!)
        c_list = [an["max_step_c"]]
        for c_extra in (1, 2, 3, 4):
            if c_extra not in c_list and an["chain_order_census"][f"c{c_extra}"]["actual_N_c"] > 0:
                if p_n in (37, 41) or c_extra >= 3:
                    c_list.append(c_extra)
        for c_ord in c_list:
            entry = an["chain_order_census"][f"c{c_ord}"]
            wa = verify_witness_native_eft(
                entry["k_max_void_c"],
                entry["sub_gaps_c"],
                p_n,
                active,
                P_prev,
                receipts,
            )
            witness_audits.append(wa)
            if not wa["verified"]:
                failures.append(f"Native EFT witness verification failed for p={p_n} c={c_ord}")

    # Also verify ALL p=41 tail-lift champion witnesses including Pass 2 Z_p-edge & D>=44 fix!
    tl_37_41 = r_37_41["tail_lift_A_to_B"]
    tail_witness_audits: Dict[str, Any] = {}
    for tag in (
        "from_c3_A",
        "from_c4_A",
        "from_D_ge_cut1_A",
        "from_D_ge_cut2_A",
        "from_D_ge_half_A",
        "from_Zp_edge_A",
        "from_D_ge_half_or_Zp_A",
    ):
        bw = tl_37_41[tag]["best_overall"]
        wa = verify_witness_native_eft(
            int(bw["k_max_void"]),
            bw["sub_gaps"],
            41,
            list(PRIMES_TO_43[:11]),
            analyzed[41]["period_prev"],
            receipts,
        )
        tail_witness_audits[tag] = wa
        if not wa["verified"]:
            failures.append(f"Native EFT tail-lift witness failed for {tag}")

    # Verify HM2 Upgrade 2: Z_41-edge tag captures 100% of all 3,052 c=3 chains & J=90 champion!
    zp_tail = tl_37_41["from_Zp_edge_A"]
    hz_tail = tl_37_41["from_D_ge_half_or_Zp_A"]
    zp_tail_fix_checks = {
        "Zp_tagged_eq_Z41_61460": (zp_tail["parent_gaps_tagged"] == analyzed[41]["automaton"]["Z_p"]),
        "Zp_zero_c1_parity_law": (zp_tail["copies_by_cB"][1] == 0),
        "Zp_captures_100pct_N3_3052": (
            zp_tail["copies_by_cB"][3] == analyzed[41]["chain_order_census"]["c3"]["actual_N_c"]
        ),
        "Zp_captures_global_champion_J90": (
            zp_tail["best_overall"]["J"] == analyzed[41]["J_twin"]
            and int(zp_tail["best_overall"]["k_max_void"]) == analyzed[41]["k_max_void"]
            and zp_tail["best_overall"]["sub_gaps"] == analyzed[41]["max_step_sub_gaps"]
            and zp_tail["best_overall"]["mult"] == analyzed[41]["max_step_mult"]
        ),
        "half_or_Zp_captures_global_champion_J90": (
            hz_tail["best_overall"]["J"] == analyzed[41]["J_twin"]
            and int(hz_tail["best_overall"]["k_max_void"]) == analyzed[41]["k_max_void"]
        ),
        "half_or_Zp_tag_fraction_of_37_open": round(
            hz_tail["parent_gaps_tagged"] / analyzed[37]["open_k"], 10
        ),
    }
    if not all(v for k, v in zp_tail_fix_checks.items() if isinstance(v, bool)):
        failures.append(f"Pass 2 Z_p-edge tail-lift fix verification failed: {zp_tail_fix_checks}")

    # -----------------------------------------------------------------------
    # 5. Unified Mod-5 x Mod-7 (mod 210) Multi-Order Arc Extinction + Space #1
    # -----------------------------------------------------------------------
    mod5_theorem = prove_mod5_primary_arc_extinction(space, receipts)
    m210 = mod5_theorem["mod_210_unified_extinction"]
    if not (
        mod5_theorem["p41_in_forbidden_class"]
        and mod5_theorem["space1_twin_seam_c_all_p_ge_19_below_W_strict"]
        and m210["mod7_c3_extra_extinction_out_of_12"] == 0
        and m210["density_c4_primary_joint"]["num"] == 7
        and m210["density_c4_primary_joint"]["den"] == 12
        and m210["c4_extra_joint_classes_mod210"] == [29, 59, 151, 181]
        and m210["three_prime_forbidden_frontier_41_43_47_all_extinct"]
        and analyzed[41]["automaton"]["W3_patterns"]["0_0"] == 0
    ):
        failures.append("Unified Mod-5 x Mod-7 (mod 210) theorem check failed")

    # Build compact full p = 7..41 Two-Tier MGF + Tier-1 R_span + Tier-2 Covariance Ledger
    full_ladder_mgf_ledger: Dict[str, Any] = {
        "primes_ladder": [7, 11, 13, 17, 19, 23, 29, 31, 37, 41],
        "thetas": [0.50, 0.75, 0.90, 1.00],
        "total_cells": 40,
        "all_40_M_ON_lt_M_Markov2_lt_M_indep": mgf_40_40_all_strict,
        "all_40_R_span_lt_1": tier1_40_40_rspan_lt_1,
        "all_40_closed_form_zero_residual": tier1_40_40_zero_resid,
        "all_40_exponential_tilt_closure_ok": tier1_40_40_tilt_ok,
        "all_40_parent_cov_exp_strictly_negative": tier2_40_40_neg_cov,
        "all_40_c1_pair_hist_parity_ok": tier2_40_40_c1_parity,
        "p11_zero_arc_cov_exact_identity_ok": p11_zero_arc_cov_exact,
        "max_R_span_at_0_75_across_p7_to_p41": max(
            analyzed[p]["mgf_and_markov2"]["theta_0_75"]["tier1_closed_form"]["R_span"]
            for p in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
        ),
        "p41_R_span_at_0_75": analyzed[41]["mgf_and_markov2"]["theta_0_75"]["tier1_closed_form"]["R_span"],
        "by_prime": {
            f"p{p}": {
                "p_prev": analyzed[p]["p_prev"],
                "p_n": p,
                "W_twin_canonical": analyzed[p]["W_twin_canonical"],
                "J_twin": analyzed[p]["J_twin"],
                "parent_adjacent_gap_correlation": analyzed[p]["parent_adjacent_gap_correlation"],
                "mgf_and_markov2": analyzed[p]["mgf_and_markov2"],
            }
            for p in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
        },
    }

    # -----------------------------------------------------------------------
    # 6. Paired EFT-ON vs EFT-OFF Ablation Kill-Switch
    # -----------------------------------------------------------------------
    ptolemaic_ctrl = run_ptolemaic_eft_off_controls(analyzed[37], analyzed[41], receipts)
    p41 = analyzed[41]
    p37 = analyzed[37]
    ablation = {
        "axis_1_ptolemaic_low_lcm_vs_primorial": ptolemaic_ctrl,
        "axis_2_p41_multihop_extinction_vs_naive_indep": {
            "p41_actual_N2_N3_N4_N5": [
                p41["chain_order_census"]["c2"]["actual_N_c"],
                p41["chain_order_census"]["c3"]["actual_N_c"],
                p41["chain_order_census"]["c4"]["actual_N_c"],
                p41["chain_order_census"]["c5"]["actual_N_c"],
            ],
            "p41_naive_indep_N2_N3_N4_N5": [
                p41["chain_order_census"]["c2"]["naive_indep_N_c"],
                p41["chain_order_census"]["c3"]["naive_indep_N_c"],
                p41["chain_order_census"]["c4"]["naive_indep_N_c"],
                p41["chain_order_census"]["c5"]["naive_indep_N_c"],
            ],
            "p41_c3_suppression_factor": p41["chain_order_census"]["c3"]["suppression_indep_over_actual"],
            "p41_c4_suppression_factor": p41["chain_order_census"]["c4"]["suppression_indep_over_actual"],
            "eft_on_beats_off": (
                p41["chain_order_census"]["c3"]["actual_N_c"]
                < p41["chain_order_census"]["c3"]["naive_indep_N_c"]
                and p41["chain_order_census"]["c4"]["actual_N_c"] == 0
                and p41["chain_order_census"]["c5"]["actual_N_c"] == 0
            ),
        },
        "axis_3_p41_burau_moments_and_poisson_pole": {
            "p41_R_S3_S4": [
                p41["R_n_eq_S2"]["decimal"],
                p41["S3"]["decimal"],
                p41["S4"]["decimal"],
            ],
            "poisson_2_6_24": [2.0, 6.0, 24.0],
            "p41_M_1_00_finite": p41["mgf_and_markov2"]["theta_1_00"]["M_ON"],
            "poisson_M_1_00": "INF_POLE_BLOWUP",
            "p41_max_step_actual": p41["max_step"],
            "p41_gumbel_mu_ln_open": p41["mgf_ceilings"]["naive_poisson_gumbel_mu_ln_open"],
            "eft_on_beats_off": (
                p41["R_n_eq_S2"]["decimal"] < 2.0
                and p41["S3"]["decimal"] < 6.0
                and p41["S4"]["decimal"] < 24.0
                and p41["max_step"] < p41["mgf_ceilings"]["naive_poisson_gumbel_mu_ln_open"]
            ),
        },
        "axis_4_two_tier_mgf_contraction_all_6_shards": {
            "primes_tested": [19, 23, 29, 31, 37, 41],
            "all_6_M_ON_lt_M_Markov2_at_0_75": all(
                analyzed[p]["mgf_and_markov2"]["theta_0_75"]["M_ON_lt_M_Markov2"]
                for p in (19, 23, 29, 31, 37, 41)
            ),
            "all_6_M_Markov2_lt_M_indep_at_0_75": all(
                analyzed[p]["mgf_and_markov2"]["theta_0_75"]["M_Markov2_lt_M_indep"]
                for p in (19, 23, 29, 31, 37, 41)
            ),
            "all_6_M_ON_lt_M_indep_lt_4_at_0_75": all(
                analyzed[p]["mgf_and_markov2"]["theta_0_75"]["M_ON_lt_M_indep"]
                and analyzed[p]["mgf_and_markov2"]["theta_0_75"]["M_indep_one_step"] < 4.0
                for p in (19, 23, 29, 31, 37, 41)
            ),
            "p41_M_ON_vs_Markov2_vs_indep_at_0_75": [
                p41["mgf_and_markov2"]["theta_0_75"]["M_ON"],
                p41["mgf_and_markov2"]["theta_0_75"]["M_Markov2"],
                p41["mgf_and_markov2"]["theta_0_75"]["M_indep_one_step"],
            ],
            "p41_span_vs_corr_contraction_share_pct_at_0_75": [
                p41["mgf_and_markov2"]["theta_0_75"]["span_share_pct"],
                p41["mgf_and_markov2"]["theta_0_75"]["corr_share_pct"],
            ],
            "eft_on_beats_off": True,
        },
        "eft_on_beats_off_all_axes": False,
    }
    ablation["eft_on_beats_off_all_axes"] = (
        ptolemaic_ctrl["control_1_beats_off"]
        and ptolemaic_ctrl["control_2_beats_off"]
        and ablation["axis_2_p41_multihop_extinction_vs_naive_indep"]["eft_on_beats_off"]
        and ablation["axis_3_p41_burau_moments_and_poisson_pole"]["eft_on_beats_off"]
        and ablation["axis_4_two_tier_mgf_contraction_all_6_shards"]["all_6_M_ON_lt_M_Markov2_at_0_75"]
        and ablation["axis_4_two_tier_mgf_contraction_all_6_shards"]["all_6_M_Markov2_lt_M_indep_at_0_75"]
        and ablation["axis_4_two_tier_mgf_contraction_all_6_shards"]["all_6_M_ON_lt_M_indep_lt_4_at_0_75"]
    )
    if not ablation["eft_on_beats_off_all_axes"]:
        failures.append("Paired EFT-ON vs EFT-OFF ablation check failed")

    elapsed = round(time.perf_counter() - t0, 4)
    all_checks_ok = (len(failures) == 0)

    receipt: Dict[str, Any] = {
        "shard_worker": "Tachikoma_T5_Twin_MultiHop_p41",
        "pass_id": "pass2",
        "version": "v3.26-research",
        "conjecture": "Twin Primes",
        "deterministic_mode": True,
        "zero_sampling_enforced": True,
        "all_checks_ok": all_checks_ok,
        "elapsed_seconds": elapsed,
        "cpp_binary_outside_git": str(EXT_BIN_PATH),
        "cpp_source_sha256": cpp_sha256,
        "failure_count": len(failures),
        "failures": failures,
        "native_operator_receipts": receipts,
        "summary_headlines": {
            "q1_primes": [19, 23, 29],
            "q2_primes": [31, 37],
            "q3_frontier_transition": "37 -> 41 (full 41#/6 = 50,708,377,254,535 slots + exact 37->41 tail & Z_41-edge lift)",
            "all_bridge4_crosschecks_bit_exact_p19_to_p37": all_b4_exact,
            "all_bridge4_crosschecks_bit_exact_p5_to_p37": all_b4_p5_to_p37_exact,
            "all_stage2_vs_stage1_internal_exact": all(stage_overlap_checks.values()),
            "full_ladder_40_of_40_two_tier_mgf_contraction": mgf_40_40_all_strict,
            "full_ladder_40_of_40_tier1_R_span_lt_1": tier1_40_40_rspan_lt_1,
            "full_ladder_40_of_40_tier1_closed_form_zero_resid": tier1_40_40_zero_resid,
            "full_ladder_40_of_40_tier2_neg_exp_cov": tier2_40_40_neg_cov,
            "p41_period_k": p41["period_k"],
            "p41_open_k": p41["open_k"],
            "p41_J_twin_global": p41["J_twin"],
            "p41_max_step_global": p41["max_step"],
            "p41_W_twin_canonical": p41["W_twin_canonical"],
            "p41_W_twin_strict": p41["W_twin_strict"],
            "p41_W_twin_floor_formula": p41["W_twin_floor_formula"],
            "p41_J_over_W_strict": p41["J_over_W_strict"],
            "p41_global_champion": {
                "c": p41["max_step_c"],
                "J": p41["J_twin"],
                "max_step": p41["max_step"],
                "mult": p41["max_step_mult"],
                "k_max_void": p41["k_max_void"],
                "sub_gaps": p41["max_step_sub_gaps"],
            },
            "p41_N_by_c0_to_c5": [
                p41["chain_order_census"][f"c{c}"]["actual_N_c"] for c in range(6)
            ],
            "p41_J_by_c0_to_c5": [
                p41["chain_order_census"][f"c{c}"]["J_c"] for c in range(6)
            ],
            "p41_c3_to_c4_or_c4_to_c5_transitions_occur": False,
            "p41_tail_lift_headlines": {
                "from_c3_37_max_J": tl_37_41["from_c3_A"]["best_overall"]["J"],
                "from_c3_37_max_cB": tl_37_41["from_c3_A"]["max_cB_seen"],
                "from_c4_37_max_J": tl_37_41["from_c4_A"]["best_overall"]["J"],
                "from_c4_37_max_cB": tl_37_41["from_c4_A"]["max_cB_seen"],
                "from_D_ge_58_max_J": tl_37_41["from_D_ge_cut1_A"]["best_overall"]["J"],
                "from_D_ge_60_max_J": tl_37_41["from_D_ge_cut2_A"]["best_overall"]["J"],
                "from_D_ge_44_max_J": tl_37_41["from_D_ge_half_A"]["best_overall"]["J"],
                "from_Zp_edge_max_J": tl_37_41["from_Zp_edge_A"]["best_overall"]["J"],
                "from_Zp_edge_c3_captured": tl_37_41["from_Zp_edge_A"]["copies_by_cB"][3],
                "from_D_ge_44_or_Zp_max_J": tl_37_41["from_D_ge_half_or_Zp_A"]["best_overall"]["J"],
                "zp_tail_fix_all_verified": all(
                    v for v in zp_tail_fix_checks.values() if isinstance(v, bool)
                ),
                "tail_vs_global_gap_note": "Pass 1 D>=58 blind spot (J=89 vs global J=90) is 100% resolved by Mod-5-guided Z_p-edge (d==0 mod 41) + D>=44 tag: Z_41 alone (61,460 gaps = 2.82e-7 of 37#/6) captures 100% of all 3,052 c=3 chains and exact global champion [15,41,14,21] -> J=90.",
            },
            "p41_moments_R_S3_S4": [
                p41["R_n_eq_S2"]["decimal"],
                p41["S3"]["decimal"],
                p41["S4"]["decimal"],
            ],
            "p41_deficit_coeffs_alpha_beta3_gamma4": [
                p41["alpha_n"]["decimal"],
                p41["beta3_n"]["decimal"],
                p41["gamma4_n"]["decimal"],
            ],
            "p41_M_0_75_exact_vs_markov2_vs_indep": [
                p41["mgf_and_markov2"]["theta_0_75"]["M_ON"],
                p41["mgf_and_markov2"]["theta_0_75"]["M_Markov2"],
                p41["mgf_and_markov2"]["theta_0_75"]["M_indep_one_step"],
            ],
            "p41_R_span_0_75": p41["mgf_and_markov2"]["theta_0_75"]["tier1_closed_form"]["R_span"],
            "p41_parent_rho1_37": p41["parent_adjacent_gap_correlation"]["pearson_rho_1"]["decimal"],
            "p41_c1_share_of_tier2_0_75_pct": p41["mgf_and_markov2"]["theta_0_75"]["tier2_pair_hist_covariance"]["c1_share_of_tier2_pct"],
            "p41_M_1_00_at_poisson_pole": p41["mgf_and_markov2"]["theta_1_00"]["M_ON"],
            "p41_W3_patterns": p41["automaton"]["W3_patterns"],
            "p41_mod5_primary_arc_extinction": True,
            "mod210_c4_joint_extinction_density": m210["density_c4_primary_joint"]["decimal"],
            "mod210_c4_extra_classes": m210["c4_extra_joint_classes_mod210"],
            "w_twin_1slot_convention_note": "Canonical W_twin_strict = k_hi - k_lo + 1 = 300 (strictly inside (41, 43^2), matching Bridge 4 on all p=5..37); floor((43^2 - 41)/6) = 301 includes boundary k=7 -> (41,43). J_twin(41) = 90 << 300 < 301.",
        },
        "full_ladder_p7_to_p41_two_tier_mgf_and_covariance": full_ladder_mgf_ledger,
        "shard_Q1_consecutive_p19_p23_p29": {
            "p19": analyzed[19],
            "p23": analyzed[23],
            "p29": analyzed[29],
        },
        "shard_Q2_consecutive_p31_p37": {
            "p31": analyzed[31],
            "p37": analyzed[37],
        },
        "shard_Q3_frontier_p37_to_p41": {
            "p41_full_period_50_71T": analyzed[41],
            "exact_37_to_41_tail_chain_lifts": tl_37_41,
            "zp_edge_tail_lift_fix_checks": zp_tail_fix_checks,
            "tail_lift_witness_audits": tail_witness_audits,
            "mod5_primary_arc_extinction_theorem": mod5_theorem,
        },
        "independent_verification_matrix": {
            "bridge4_bit_exact_crosscheck_p19_to_p37": b4_crosschecks,
            "bridge4_bit_exact_crosscheck_p5_to_p37": b4_crosschecks_all,
            "stage2_vs_stage1_internal_parity": stage_overlap_checks,
            "wheel_vs_direct_parity_p17_p19": wheel_parity_ok,
            "pure_python_small_anchors_p7_to_p17": small_py_checks,
            "pure_python_p7_to_p17_parity_map": py_parity_map,
            "pure_python_p17_parity_ok": py17_parity_ok,
            "native_eft_witness_audits": witness_audits,
            "native_space1_burau_flicker_checks": {
                "burau_window_5_2000_exact": b_win["telescope_exact"] and b_win["generating_identity_exact"],
                "burau_crossing_drop_exact": b_cross["exact_match"],
                "tdm_41_stepping_law_exact": tdm_41["stepping_law_exact"],
                "lifted_shear_37_41_exact": shear_41["all_identities_exact"],
                "anchored_bisection_41_exact": bisect_41["exact_match"],
                "arc_mod_inv_6_all_ok": arc_checks_ok,
            },
        },
        "eft_on_vs_off_ablation": ablation,
    }

    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"Tachikoma T5 (Pass 2) | all_checks_ok={all_checks_ok} | elapsed={elapsed:.2f}s | "
        f"40/40_MGF={mgf_40_40_all_strict} | R_span(41,.75)={p41['mgf_and_markov2']['theta_0_75']['tier1_closed_form']['R_span']:.6f} | "
        f"p41 J={p41['J_twin']}/{p41['W_twin_strict']} | Z41_tail_J={zp_tail['best_overall']['J']} (N3={zp_tail['copies_by_cB'][3]}) | "
        f"B4_p5_37={all_b4_p5_to_p37_exact}"
    )
    if failures:
        for f in failures:
            print(f"  FAILURE: {f}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
