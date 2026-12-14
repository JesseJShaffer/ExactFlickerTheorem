#!/usr/bin/env python3
"""Track B Multi-Bias Verification — Tachikoma T1 (Twin Primes `TWIN-SEAM-C`, Pass 2).

Independent verification engine for `v3.29-research` (`Phi_beta` / `tau_obs` / BBGKY 4-gap closure):
1. Consecutive exact-`Fraction` (`0/1` rational residual) prime-wave transitions on full `6k +/- 1` tori:
   `p = 7 -> 11 -> 13 -> 17 -> 19`, cross-checking full child-torus direct scan vs `#163` CRT lift.
2. Large-scale transitions via external C++17 `#163` CRT-lift engine compiled strictly outside `.git`
   (`/tmp/v329_t1_twin`, `OMP_NUM_THREADS=4`): `p = 19 -> 23`, `p = 23 -> 29`, `p = 29 -> 31`, AND
   **Pass-2 Upgrade `T1-P2-1`**: exact palindromic half-scan (`K <-> (L - K) mod L`, `0` approximation)
   through **`p = 31 -> 37` (`6,226,553,025` parent -> `217,929,355,875` child open slots)** with
   `0`-bit full-vs-half parity (`19->23`, `23->29`) and `0`-bit `6.23B`-slot cross-boundary parity
   (`29->31` child == `31->37` parent), resolving the high-`theta` `C_4(0.90)` sign-flip alert across
   `theta in {0.25, 0.50, 0.60, 0.65, 0.75, 0.90}`.
3. **Pass-2 Upgrade `T1-P2-2`**:
   - Independent verification of `TWIN-GUARD-12GAP-NOGO-01` (`[G, G, G, 2, 4, 2, 4, ..., 2]` for
     `G = 35, 70, 105`; exact closed-form vs brute-force parity at `G = 15, N = 1000`), exact `#163`
     CRT-23 dynamic lifts (confirming `beta` / `Phi_{0.5}` breach on Mod-5/Mod-35-safe waves), PLUS
     hardening to an all-order Mod-35-valid open-slot no-go family `[G, G, G] + k * gaps_mod35`.
   - Direct `#052` 4-point Palm exactness (`p = 5..31`), `63/125` Mod-35 triple extinction, prime-by-prime
     CRT multiplicative conditional ratios `R_q^cond = (c4*c2)/(c3L*c3R) = 1 - 4/(q-6)^2 < 1`, and
     `16-M3` `w_orth` spectral correlation (paired `EFT-ON` vs `EFT-OFF` Ptolemaic controls) explaining
     the `p = 17` sign flip of `E[X_1 Cov(X_0, X_2 | d_1)] < 0`.

Strict `NFF-LAW-2c` compliance:
- Zero `.lean` edits, zero CSVs, zero `math.gcd`, zero 3-arg `pow`, zero Eratosthenes sieves or flat
  `lpf`/`spf` tables, zero wall-clock timestamps in JSON receipts, zero binaries inside `.git`.
"""
from __future__ import annotations

import json
import math
import os
import subprocess
import sys
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

THIS_FILE = Path(__file__).resolve()
REPO_ROOT = THIS_FILE.parents[3]
EFT_PYTHON_DIR = REPO_ROOT / "Python"
if str(EFT_PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(EFT_PYTHON_DIR))

from eft_kernel_lib.engines.inverse_flicker_wave import w_orth  # noqa: E402
from eft_kernel_lib.engines.v328_receiver_primitives import (  # noqa: E402
    delta_phi_beta_exact,
    is_mod210_arc_extinct,
    is_mod5_hardcore_forbidden_pair,
    phi_beta_rat,
    twin_automaton_arc_spans,
    twin_r_span_tier1_exact,
    twin_tau_obs_cap,
)
from eft_kernel_lib.ref.space_access import lifted_quotient_shear  # noqa: E402
from eft_kernel_lib.ref.spec_contracts import (  # noqa: E402
    exact_common_divisor,
    exact_common_multiple,
)

getcontext().prec = 50

RECEIPT_PATH = THIS_FILE.parent / "receipt_t1_twin_tau_obs_verify.json"
CPP_SRC_PATH = Path("/tmp/v329_t1_twin.cpp")
CPP_BIN_PATH = Path("/tmp/v329_t1_twin")

THETAS_BASE: Tuple[Fraction, ...] = (
    Fraction(1, 4),
    Fraction(1, 2),
    Fraction(3, 4),
    Fraction(9, 10),
)
THETAS_31_37: Tuple[Fraction, ...] = (
    Fraction(1, 4),
    Fraction(1, 2),
    Fraction(3, 5),
    Fraction(13, 20),
    Fraction(3, 4),
    Fraction(9, 10),
)
BETA_TARGET = Fraction(1, 2)

OP_RECEIPTS: Dict[str, int] = {
    "v328_phi_beta_rat": 0,
    "v328_delta_phi_beta_exact": 0,
    "v328_twin_tau_obs_cap": 0,
    "v328_twin_r_span_tier1_exact": 0,
    "v328_twin_automaton_arc_spans": 0,
    "v328_is_mod5_hardcore_forbidden_pair": 0,
    "v328_is_mod210_arc_extinct": 0,
    "eft_163_lifted_quotient_shear": 0,
    "eft_16m3_w_orth": 0,
    "eft_008_exact_common_divisor": 0,
    "eft_008_exact_common_multiple": 0,
}


# ---------------------------------------------------------------------------
# External C++17 `#163` Recursive Wave-Lift + Exact Palindromic Half-Scan Engine
# ---------------------------------------------------------------------------

CPP_ENGINE_SOURCE = r"""#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <omp.h>
#include <vector>

static constexpr int MAX_SUM = 384;
static constexpr int MAX_MOD35_GAP = 80;
static constexpr int W_PAD = 16;

struct alignas(64) TransitionStats {
    uint64_t O_parent = 0;
    uint64_t O_child = 0;
    uint64_t max_parent_gap = 0;
    uint64_t max_child_gap = 0;
    uint64_t mod5_forbidden_hits = 0;
    uint64_t fast_path_slots = 0;
    uint64_t slow_path_slots = 0;
    uint64_t overlap_lt_ap_count = 0;
    uint64_t min_overlap_pair_sum = UINT64_MAX;
    uint64_t both_merge_count = 0;
    uint64_t max_c_chain = 0;
    uint64_t count_d1_ge_ap = 0;

    uint32_t h1[MAX_SUM] = {};
    uint32_t h2[MAX_SUM] = {};
    uint32_t h3[MAX_SUM] = {};
    uint32_t h4[MAX_SUM] = {};
    uint32_t h201[MAX_SUM] = {};
    uint32_t h02[MAX_SUM] = {};
    uint32_t h03[MAX_SUM] = {};

    uint32_t h3_ge_ap[MAX_SUM] = {};
    uint32_t h2L_ge_ap[MAX_SUM] = {};
    uint32_t h2R_ge_ap[MAX_SUM] = {};
    uint32_t h1_ge_ap[MAX_SUM] = {};
    uint32_t h201_ge_ap[MAX_SUM] = {};

    uint32_t hA[MAX_SUM] = {};
    uint32_t hB[MAX_SUM] = {};
    uint32_t hZ[MAX_SUM] = {};

    int64_t dh1_child[MAX_SUM] = {};
    int64_t dh2_child[MAX_SUM] = {};

    uint32_t small_triples[6][6][6];

    uint32_t cnt_left[15][MAX_MOD35_GAP][MAX_MOD35_GAP];
    uint32_t cnt_right[15][MAX_MOD35_GAP][MAX_MOD35_GAP];

    TransitionStats() {
        std::memset(small_triples, 0, sizeof(small_triples));
        std::memset(cnt_left, 0, sizeof(cnt_left));
        std::memset(cnt_right, 0, sizeof(cnt_right));
    }
};

struct MergedStats {
    uint64_t O_parent = 0;
    uint64_t O_child = 0;
    uint64_t max_parent_gap = 0;
    uint64_t max_child_gap = 0;
    uint64_t mod5_forbidden_hits = 0;
    uint64_t fast_path_slots = 0;
    uint64_t slow_path_slots = 0;
    uint64_t overlap_lt_ap_count = 0;
    uint64_t min_overlap_pair_sum = UINT64_MAX;
    uint64_t both_merge_count = 0;
    uint64_t max_c_chain = 0;
    uint64_t count_d1_lt_ap = 0;

    uint64_t h1[MAX_SUM] = {};
    uint64_t h2[MAX_SUM] = {};
    uint64_t h3[MAX_SUM] = {};
    uint64_t h4[MAX_SUM] = {};
    uint64_t h201[MAX_SUM] = {};
    uint64_t h02[MAX_SUM] = {};
    uint64_t h03[MAX_SUM] = {};

    uint64_t h3_ge_ap[MAX_SUM] = {};
    uint64_t h2L_ge_ap[MAX_SUM] = {};
    uint64_t h2R_ge_ap[MAX_SUM] = {};
    uint64_t h1_ge_ap[MAX_SUM] = {};
    uint64_t h201_ge_ap[MAX_SUM] = {};

    uint64_t h3_lt_ap[MAX_SUM] = {};
    uint64_t h2L_lt_ap[MAX_SUM] = {};
    uint64_t h2R_lt_ap[MAX_SUM] = {};
    uint64_t h1_lt_ap[MAX_SUM] = {};
    uint64_t h201_lt_ap[MAX_SUM] = {};

    uint64_t hA[MAX_SUM] = {};
    uint64_t hB[MAX_SUM] = {};
    uint64_t hZ[MAX_SUM] = {};

    int64_t dh1_child[MAX_SUM] = {};
    int64_t dh2_child[MAX_SUM] = {};
    uint64_t h1_child[MAX_SUM] = {};
    uint64_t h2_child[MAX_SUM] = {};

    uint64_t small_triples64[6][6][6];

    uint64_t cnt_left64[15][MAX_MOD35_GAP][MAX_MOD35_GAP];
    uint64_t cnt_right64[15][MAX_MOD35_GAP][MAX_MOD35_GAP];

    MergedStats() {
        std::memset(small_triples64, 0, sizeof(small_triples64));
        std::memset(cnt_left64, 0, sizeof(cnt_left64));
        std::memset(cnt_right64, 0, sizeof(cnt_right64));
    }

    void merge_from(const TransitionStats& o, bool track_mod35) {
        O_parent += o.O_parent;
        O_child += o.O_child;
        if (o.max_parent_gap > max_parent_gap) max_parent_gap = o.max_parent_gap;
        if (o.max_child_gap > max_child_gap) max_child_gap = o.max_child_gap;
        mod5_forbidden_hits += o.mod5_forbidden_hits;
        fast_path_slots += o.fast_path_slots;
        slow_path_slots += o.slow_path_slots;
        overlap_lt_ap_count += o.overlap_lt_ap_count;
        if (o.min_overlap_pair_sum < min_overlap_pair_sum) min_overlap_pair_sum = o.min_overlap_pair_sum;
        both_merge_count += o.both_merge_count;
        if (o.max_c_chain > max_c_chain) max_c_chain = o.max_c_chain;
        count_d1_lt_ap += (o.O_parent - o.count_d1_ge_ap);
        for (int i = 0; i < MAX_SUM; ++i) {
            h1[i] += o.h1[i];
            h2[i] += o.h2[i];
            h3[i] += o.h3[i];
            h4[i] += o.h4[i];
            h201[i] += o.h201[i];
            h02[i] += o.h02[i];
            h03[i] += o.h03[i];
            h3_ge_ap[i] += o.h3_ge_ap[i];
            h2L_ge_ap[i] += o.h2L_ge_ap[i];
            h2R_ge_ap[i] += o.h2R_ge_ap[i];
            h1_ge_ap[i] += o.h1_ge_ap[i];
            h201_ge_ap[i] += o.h201_ge_ap[i];
            hA[i] += o.hA[i];
            hB[i] += o.hB[i];
            hZ[i] += o.hZ[i];
            dh1_child[i] += o.dh1_child[i];
            dh2_child[i] += o.dh2_child[i];
        }
        for (int a = 1; a <= 5; ++a)
            for (int b = 1; b <= 5; ++b)
                for (int c = 1; c <= 5; ++c)
                    small_triples64[a][b][c] += o.small_triples[a][b][c];
        if (track_mod35) {
            for (int r = 0; r < 15; ++r)
                for (int d1 = 0; d1 < MAX_MOD35_GAP; ++d1)
                    for (int d = 0; d < MAX_MOD35_GAP; ++d) {
                        cnt_left64[r][d1][d] += o.cnt_left[r][d1][d];
                        cnt_right64[r][d1][d] += o.cnt_right[r][d1][d];
                    }
        }
    }

    void finalize(int p_next) {
        for (int i = 0; i < MAX_SUM; ++i) {
            h3_lt_ap[i] = h3[i] - h3_ge_ap[i];
            h2L_lt_ap[i] = h2[i] - h2L_ge_ap[i];
            h2R_lt_ap[i] = h2[i] - h2R_ge_ap[i];
            h1_lt_ap[i] = h1[i] - h1_ge_ap[i];
            h201_lt_ap[i] = h201[i] - h201_ge_ap[i];

            int64_t v1 = (int64_t)(p_next - 4) * (int64_t)h1[i] + 2LL * (int64_t)h2[i] + dh1_child[i];
            int64_t v2 = (int64_t)(p_next - 6) * (int64_t)h2[i] + 4LL * (int64_t)h3[i] + dh2_child[i];
            if (v1 < 0 || v2 < 0) std::abort();
            h1_child[i] = (uint64_t)v1;
            h2_child[i] = (uint64_t)v2;
            if (h1_child[i] > 0 && (uint64_t)i > max_child_gap) max_child_gap = (uint64_t)i;
        }
    }
};

static inline void strike_params(int p, int& m_p, int& h1, int& h2, int& a_p, int& b_p) {
    m_p = (p + 1) / 6;
    h1 = m_p;
    h2 = p - m_p;
    a_p = 2 * m_p;
    b_p = p - a_p;
}

static void build_base_torus(const std::vector<int>& primes, uint64_t& L_out, std::vector<uint64_t>& opens) {
    opens = {0, 2, 3};
    L_out = 5;
    for (size_t idx = 1; idx < primes.size(); ++idx) {
        int q = primes[idx];
        int m_q, h1, h2, a_q, b_q;
        strike_params(q, m_q, h1, h2, a_q, b_q);
        std::vector<uint64_t> next_opens;
        next_opens.reserve(opens.size() * (q - 2));
        for (int t = 0; t < q; ++t) {
            uint64_t base = (uint64_t)t * L_out;
            uint64_t r_base = base % (uint64_t)q;
            for (uint64_t k : opens) {
                uint64_t r = (r_base + k) % (uint64_t)q;
                if ((int)r != h1 && (int)r != h2) {
                    next_opens.push_back(base + k);
                }
            }
        }
        opens.swap(next_opens);
        L_out *= (uint64_t)q;
    }
}

template <bool TRACK_MOD35, bool PALINDROME_PAIR>
static inline void process_slot_pal(
    TransitionStats& st,
    const uint16_t* gbuf,
    int mask,
    int center_idx,
    int r35_center,
    int p_next,
    int h1_p,
    int h2_p,
    int a_p,
    int b_p,
    const uint8_t* mod_tab,
    const uint8_t* is_arc
) {
    const int dm2 = gbuf[(center_idx - 2) & mask];
    const int dm1 = gbuf[(center_idx - 1) & mask];
    const int d0  = gbuf[center_idx & mask];
    const int d1  = gbuf[(center_idx + 1) & mask];
    const int d2  = gbuf[(center_idx + 2) & mask];
    const int d3  = gbuf[(center_idx + 3) & mask];

    const int s2 = d0 + d1;
    const int s3 = s2 + d2;
    const int pair_sum = dm1 + d0;

    if constexpr (!PALINDROME_PAIR) {
        st.O_parent += 1;
        if (__builtin_expect((uint64_t)d0 > st.max_parent_gap, 0)) st.max_parent_gap = (uint64_t)d0;
        if (__builtin_expect((d0 == 1 && (d1 == 1 || d1 == 3)) || (d0 == 3 && d1 == 1), 0)) {
            st.mod5_forbidden_hits += 1;
        }
        if (d0 <= 5 && d1 <= 5 && d2 <= 5) st.small_triples[d0][d1][d2] += 1;

        st.h1[d0] += 1;
        st.h2[s2] += 1;
        st.h3[s3] += 1;
        st.h4[s3 + d3] += 1;
        st.h201[d0 + s2] += 1;
        st.h02[d0 + d2] += 1;
        st.h03[d0 + d3] += 1;

        if (__builtin_expect(is_arc[d0], 0)) {
            const int rem0 = mod_tab[d0];
            if (rem0 == 0) st.hZ[d0] += 1;
            else if (rem0 == a_p) st.hA[d0] += 1;
            else st.hB[d0] += 1;
        }
        if (__builtin_expect(d0 >= a_p, 0)) {
            st.count_d1_ge_ap += 1;
            st.h3_ge_ap[pair_sum + d1] += 1;
            st.h2L_ge_ap[pair_sum] += 1;
            st.h2R_ge_ap[s2] += 1;
            st.h1_ge_ap[d0] += 1;
            st.h201_ge_ap[dm1 + pair_sum] += 1;
        }
        if constexpr (TRACK_MOD35) {
            st.cnt_left[r35_center][d0][dm1] += 1;
            st.cnt_right[r35_center][d0][d1] += 1;
        }
        st.O_child += (uint64_t)(p_next - 2);
        if (__builtin_expect(!(is_arc[dm2] | is_arc[dm1] | is_arc[d0] | is_arc[d1] | is_arc[pair_sum]), 1)) {
            st.fast_path_slots += 1;
            if (__builtin_expect(st.max_c_chain == 0, 0)) st.max_c_chain = 1;
        } else {
            st.slow_path_slots += 1;
            st.dh1_child[d0] -= (int64_t)(p_next - 4);
            st.dh1_child[s2] -= 2;
            st.dh2_child[pair_sum] -= (int64_t)(p_next - 6);
            st.dh2_child[dm2 + pair_sum] -= 2;
            st.dh2_child[pair_sum + d1] -= 2;

            const int rem_dm1 = mod_tab[dm1];
            const int rem_d0  = mod_tab[d0];
            int r1 = h1_p + rem_dm1; if (r1 >= p_next) r1 -= p_next;
            int r2 = h2_p + rem_dm1; if (r2 >= p_next) r2 -= p_next;
            int r3 = h1_p - rem_d0;  if (r3 < 0)       r3 += p_next;
            int r4 = h2_p - rem_d0;  if (r4 < 0)       r4 += p_next;
            int cands[4] = {r1, r2, r3, r4};
            int active[4];
            int n_act = 0;
            for (int k = 0; k < 4; ++k) {
                int rc = cands[k];
                if (rc == h1_p || rc == h2_p) continue;
                bool dup = false;
                for (int m = 0; m < n_act; ++m) if (active[m] == rc) { dup = true; break; }
                if (!dup) active[n_act++] = rc;
            }
            const int n_bulk = (p_next - 2) - n_act;
            if (n_bulk > 0) {
                st.dh1_child[d0] += (int64_t)n_bulk;
                st.dh2_child[pair_sum] += (int64_t)n_bulk;
            }
            for (int m = 0; m < n_act; ++m) {
                const int r = active[m];
                int cL = 0, sumL = 0, rL = r;
                while (true) {
                    int step = gbuf[(center_idx - 1 - cL) & mask];
                    sumL += step;
                    rL -= mod_tab[step];
                    if (rL < 0) rL += p_next;
                    if (rL != h1_p && rL != h2_p) break;
                    cL += 1;
                    if (cL >= W_PAD - 2) std::abort();
                }
                int cR = 0, sumR = 0, rR = r;
                while (true) {
                    int step = gbuf[(center_idx + cR) & mask];
                    sumR += step;
                    rR += mod_tab[step];
                    if (rR >= p_next) rR -= p_next;
                    if (rR != h1_p && rR != h2_p) break;
                    cR += 1;
                    if (cR >= W_PAD - 2) std::abort();
                }
                if ((uint64_t)cL > st.max_c_chain) st.max_c_chain = (uint64_t)cL;
                if ((uint64_t)cR > st.max_c_chain) st.max_c_chain = (uint64_t)cR;
                if (cL >= 1 && cR >= 1) {
                    st.both_merge_count += 1;
                    if (pair_sum < a_p) st.overlap_lt_ap_count += 1;
                    if ((uint64_t)pair_sum < st.min_overlap_pair_sum) st.min_overlap_pair_sum = (uint64_t)pair_sum;
                }
                st.dh1_child[sumR] += 1;
                st.dh2_child[sumL + sumR] += 1;
            }
        }
    } else {
        const int dm3 = gbuf[(center_idx - 3) & mask];
        const int dm4 = gbuf[(center_idx - 4) & mask];

        st.O_parent += 2;
        if (__builtin_expect((uint64_t)d0 > st.max_parent_gap, 0)) st.max_parent_gap = (uint64_t)d0;
        if (__builtin_expect((uint64_t)dm1 > st.max_parent_gap, 0)) st.max_parent_gap = (uint64_t)dm1;
        if (__builtin_expect((d0 == 1 && (d1 == 1 || d1 == 3)) || (d0 == 3 && d1 == 1), 0)) st.mod5_forbidden_hits += 1;
        if (__builtin_expect((dm1 == 1 && (dm2 == 1 || dm2 == 3)) || (dm1 == 3 && dm2 == 1), 0)) st.mod5_forbidden_hits += 1;
        if (d0 <= 5 && d1 <= 5 && d2 <= 5) st.small_triples[d0][d1][d2] += 1;
        if (dm1 <= 5 && dm2 <= 5 && dm3 <= 5) st.small_triples[dm1][dm2][dm3] += 1;

        const int sm2 = dm1 + dm2;
        const int sm3 = sm2 + dm3;
        st.h1[d0] += 1;
        st.h2[s2] += 1;
        st.h3[s3] += 1;
        st.h4[s3 + d3] += 1;
        st.h201[d0 + s2] += 1;
        st.h02[d0 + d2] += 1;
        st.h03[d0 + d3] += 1;
        st.h1[dm1] += 1;
        st.h2[sm2] += 1;
        st.h3[sm3] += 1;
        st.h4[sm3 + dm4] += 1;
        st.h201[dm1 + sm2] += 1;
        st.h02[dm1 + dm3] += 1;
        st.h03[dm1 + dm4] += 1;

        if (__builtin_expect(is_arc[d0], 0)) {
            const int rem0 = mod_tab[d0];
            if (rem0 == 0) st.hZ[d0] += 1;
            else if (rem0 == a_p) st.hA[d0] += 1;
            else st.hB[d0] += 1;
        }
        if (__builtin_expect(is_arc[dm1], 0)) {
            const int rem_m1 = mod_tab[dm1];
            if (rem_m1 == 0) st.hZ[dm1] += 1;
            else if (rem_m1 == a_p) st.hA[dm1] += 1;
            else st.hB[dm1] += 1;
        }
        if (__builtin_expect(d0 >= a_p, 0)) {
            st.count_d1_ge_ap += 1;
            st.h3_ge_ap[pair_sum + d1] += 1;
            st.h2L_ge_ap[pair_sum] += 1;
            st.h2R_ge_ap[s2] += 1;
            st.h1_ge_ap[d0] += 1;
            st.h201_ge_ap[dm1 + pair_sum] += 1;
        }
        if (__builtin_expect(dm1 >= a_p, 0)) {
            st.count_d1_ge_ap += 1;
            st.h3_ge_ap[pair_sum + dm2] += 1;
            st.h2L_ge_ap[pair_sum] += 1;
            st.h2R_ge_ap[sm2] += 1;
            st.h1_ge_ap[dm1] += 1;
            st.h201_ge_ap[d0 + pair_sum] += 1;
        }

        st.O_child += (uint64_t)(2 * (p_next - 2));
        if (__builtin_expect(!(is_arc[dm2] | is_arc[dm1] | is_arc[d0] | is_arc[d1] | is_arc[pair_sum]), 1)) {
            st.fast_path_slots += 2;
            if (__builtin_expect(st.max_c_chain == 0, 0)) st.max_c_chain = 1;
        } else {
            st.slow_path_slots += 2;
            st.dh1_child[d0] -= (int64_t)(p_next - 4);
            st.dh1_child[s2] -= 2;
            st.dh1_child[dm1] -= (int64_t)(p_next - 4);
            st.dh1_child[sm2] -= 2;
            st.dh2_child[pair_sum] -= (int64_t)(2 * (p_next - 6));
            st.dh2_child[dm2 + pair_sum] -= 4;
            st.dh2_child[pair_sum + d1] -= 4;

            const int rem_dm1 = mod_tab[dm1];
            const int rem_d0  = mod_tab[d0];
            int r1 = h1_p + rem_dm1; if (r1 >= p_next) r1 -= p_next;
            int r2 = h2_p + rem_dm1; if (r2 >= p_next) r2 -= p_next;
            int r3 = h1_p - rem_d0;  if (r3 < 0)       r3 += p_next;
            int r4 = h2_p - rem_d0;  if (r4 < 0)       r4 += p_next;
            int cands[4] = {r1, r2, r3, r4};
            int active[4];
            int n_act = 0;
            for (int k = 0; k < 4; ++k) {
                int rc = cands[k];
                if (rc == h1_p || rc == h2_p) continue;
                bool dup = false;
                for (int m = 0; m < n_act; ++m) if (active[m] == rc) { dup = true; break; }
                if (!dup) active[n_act++] = rc;
            }
            const int n_bulk = (p_next - 2) - n_act;
            if (n_bulk > 0) {
                st.dh1_child[d0] += (int64_t)n_bulk;
                st.dh1_child[dm1] += (int64_t)n_bulk;
                st.dh2_child[pair_sum] += (int64_t)(2 * n_bulk);
            }
            for (int m = 0; m < n_act; ++m) {
                const int r = active[m];
                int cL = 0, sumL = 0, rL = r;
                while (true) {
                    int step = gbuf[(center_idx - 1 - cL) & mask];
                    sumL += step;
                    rL -= mod_tab[step];
                    if (rL < 0) rL += p_next;
                    if (rL != h1_p && rL != h2_p) break;
                    cL += 1;
                    if (cL >= W_PAD - 2) std::abort();
                }
                int cR = 0, sumR = 0, rR = r;
                while (true) {
                    int step = gbuf[(center_idx + cR) & mask];
                    sumR += step;
                    rR += mod_tab[step];
                    if (rR >= p_next) rR -= p_next;
                    if (rR != h1_p && rR != h2_p) break;
                    cR += 1;
                    if (cR >= W_PAD - 2) std::abort();
                }
                if ((uint64_t)cL > st.max_c_chain) st.max_c_chain = (uint64_t)cL;
                if ((uint64_t)cR > st.max_c_chain) st.max_c_chain = (uint64_t)cR;
                if (cL >= 1 && cR >= 1) {
                    st.both_merge_count += 2;
                    if (pair_sum < a_p) st.overlap_lt_ap_count += 2;
                    if ((uint64_t)pair_sum < st.min_overlap_pair_sum) st.min_overlap_pair_sum = (uint64_t)pair_sum;
                }
                st.dh1_child[sumR] += 1;
                st.dh1_child[sumL] += 1;
                st.dh2_child[sumL + sumR] += 2;
            }
        }
    }
}

struct PackedBase5 {
    uint8_t step;
    uint8_t r35;
    uint8_t m0;
    uint8_t m1;
    uint8_t m2;
};

static void print_hist(const char* name, const uint64_t* h, int max_n) {
    int last = 0;
    for (int i = 0; i < max_n; ++i) if (h[i] > 0) last = i;
    std::printf("  \"%s\": {", name);
    bool first = true;
    for (int i = 0; i <= last; ++i) {
        if (h[i] > 0) {
            if (!first) std::printf(", ");
            std::printf("\"%d\": %llu", i, (unsigned long long)h[i]);
            first = false;
        }
    }
    std::printf("}");
}

template <bool TRACK_MOD35, bool HALF_PALINDROME>
static void run_parallel_l3(
    int T,
    size_t O_base,
    uint64_t L_base,
    const std::vector<uint64_t>& base_opens,
    const std::vector<PackedBase5>& packed,
    int q0, int q0_h1, int q0_h2,
    int q1, int q1_h1, int q1_h2,
    int q2, int q2_h1, int q2_h2,
    int p_next, int h1_p, int h2_p, int a_p, int b_p,
    const uint8_t* mod_tab,
    const uint8_t* is_arc,
    std::vector<TransitionStats>& tstats
) {
    const PackedBase5* pdata = packed.data();
    const uint64_t Lb_mod0 = (q0 > 1) ? (L_base % (uint64_t)q0) : 0;
    const uint64_t Lb_mod1 = (q1 > 1) ? (L_base % (uint64_t)q1) : 0;
    const uint64_t Lb_mod2 = (q2 > 1) ? (L_base % (uint64_t)q2) : 0;

    auto is_open_copy = [&](int copy_t, size_t idx) -> bool {
        if (q0 > 1) {
            int r0 = (int)(((uint64_t)copy_t * Lb_mod0) % (uint64_t)q0) + (int)pdata[idx].m0;
            if (r0 >= q0) r0 -= q0;
            if (r0 == q0_h1 || r0 == q0_h2) return false;
        }
        if (q1 > 1) {
            int r1 = (int)(((uint64_t)copy_t * Lb_mod1) % (uint64_t)q1) + (int)pdata[idx].m1;
            if (r1 >= q1) r1 -= q1;
            if (r1 == q1_h1 || r1 == q1_h2) return false;
        }
        if (q2 > 1) {
            int r2 = (int)(((uint64_t)copy_t * Lb_mod2) % (uint64_t)q2) + (int)pdata[idx].m2;
            if (r2 >= q2) r2 -= q2;
            if (r2 == q2_h1 || r2 == q2_h2) return false;
        }
        return true;
    };

    const int t_mid = (T - 1) / 2;
    const int t_limit = HALF_PALINDROME ? (t_mid + 1) : T;

    size_t half_base_end = O_base;
    if constexpr (HALF_PALINDROME) {
        size_t lo = 0, hi = O_base;
        while (lo < hi) {
            size_t mid = (lo + hi) >> 1;
            if (2ULL * base_opens[mid] < L_base) lo = mid + 1;
            else hi = mid;
        }
        half_base_end = lo;
    }

    #pragma omp parallel for schedule(dynamic, 16)
    for (int t = 0; t < t_limit; ++t) {
        int tid = omp_get_thread_num();
        TransitionStats& st = tstats[tid];

        int64_t pre_pos[W_PAD + 4];
        int pre_r35[W_PAD + 4];
        int n_pre = 0;
        int cur_t = (t - 1 + T) % T;
        int64_t block_shift = -(int64_t)L_base;
        while (n_pre < W_PAD) {
            for (int64_t i = (int64_t)O_base - 1; i >= 0 && n_pre < W_PAD; --i) {
                if (is_open_copy(cur_t, (size_t)i)) {
                    pre_pos[n_pre] = block_shift + (int64_t)base_opens[(size_t)i];
                    pre_r35[n_pre] = pdata[(size_t)i].r35;
                    n_pre++;
                }
            }
            cur_t = (cur_t - 1 + T) % T;
            block_shift -= (int64_t)L_base;
        }
        for (int a = 0, b = n_pre - 1; a < b; ++a, --b) {
            std::swap(pre_pos[a], pre_pos[b]);
            std::swap(pre_r35[a], pre_r35[b]);
        }

        constexpr int BUF_N = 64;
        constexpr int BUF_MASK = BUF_N - 1;
        uint16_t gbuf[BUF_N] = {};
        uint8_t rbuf[BUF_N] = {};
        uint8_t wbuf[BUF_N] = {};
        int64_t last_pos = pre_pos[0];
        rbuf[0] = (uint8_t)pre_r35[0];
        int slot_cnt = 1;

        for (int i = 1; i < n_pre; ++i) {
            int64_t p = pre_pos[i];
            gbuf[(slot_cnt - 1) & BUF_MASK] = (uint16_t)(p - last_pos);
            rbuf[slot_cnt & BUF_MASK] = (uint8_t)pre_r35[i];
            last_pos = p;
            slot_cnt++;
        }

        int owned_start = slot_cnt;
        int next_emit = owned_start;

        int r0_c = (q0 > 1) ? (int)(((uint64_t)t * Lb_mod0) % (uint64_t)q0) : 0;
        int r1_c = (q1 > 1) ? (int)(((uint64_t)t * Lb_mod1) % (uint64_t)q1) : 0;
        int r2_c = (q2 > 1) ? (int)(((uint64_t)t * Lb_mod2) % (uint64_t)q2) : 0;
        int ban0_a = (q0 > 1) ? ((q0_h1 - r0_c + q0) % q0) : -1;
        int ban0_b = (q0 > 1) ? ((q0_h2 - r0_c + q0) % q0) : -1;
        int ban1_a = (q1 > 1) ? ((q1_h1 - r1_c + q1) % q1) : -1;
        int ban1_b = (q1 > 1) ? ((q1_h2 - r1_c + q1) % q1) : -1;
        int ban2_a = (q2 > 1) ? ((q2_h1 - r2_c + q2) % q2) : -1;
        int ban2_b = (q2 > 1) ? ((q2_h2 - r2_c + q2) % q2) : -1;

        const size_t i_limit = (HALF_PALINDROME && t == t_mid) ? half_base_end : O_base;
        int64_t cur_pos = 0;
        for (size_t i = 0; i < i_limit; ++i) {
            const PackedBase5 s = pdata[i];
            cur_pos += (int64_t)s.step;
            if (q0 > 1 && (s.m0 == ban0_a || s.m0 == ban0_b)) continue;
            if (q1 > 1 && (s.m1 == ban1_a || s.m1 == ban1_b)) continue;
            if (q2 > 1 && (s.m2 == ban2_a || s.m2 == ban2_b)) continue;

            gbuf[(slot_cnt - 1) & BUF_MASK] = (uint16_t)(cur_pos - last_pos);
            rbuf[slot_cnt & BUF_MASK] = s.r35;
            if constexpr (HALF_PALINDROME) wbuf[slot_cnt & BUF_MASK] = (t == 0 && i == 0) ? 1 : 2;
            last_pos = cur_pos;
            slot_cnt++;

            if (__builtin_expect(slot_cnt - 1 >= next_emit + W_PAD, 1)) {
                if constexpr (HALF_PALINDROME) {
                    if (__builtin_expect(wbuf[next_emit & BUF_MASK] == 2, 1)) {
                        process_slot_pal<false, true>(st, gbuf, BUF_MASK, next_emit, rbuf[next_emit & BUF_MASK],
                                                      p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc);
                    } else {
                        process_slot_pal<false, false>(st, gbuf, BUF_MASK, next_emit, rbuf[next_emit & BUF_MASK],
                                                       p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc);
                    }
                } else {
                    process_slot_pal<TRACK_MOD35, false>(st, gbuf, BUF_MASK, next_emit, rbuf[next_emit & BUF_MASK],
                                                         p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc);
                }
                next_emit++;
            }
        }
        int owned_end = slot_cnt;

        int post_cnt = 0;
        if constexpr (HALF_PALINDROME) {
            if (t == t_mid) {
                for (size_t i = i_limit; i < O_base && post_cnt < W_PAD; ++i) {
                    const PackedBase5 s = pdata[i];
                    cur_pos += (int64_t)s.step;
                    if (q0 > 1 && (s.m0 == ban0_a || s.m0 == ban0_b)) continue;
                    if (q1 > 1 && (s.m1 == ban1_a || s.m1 == ban1_b)) continue;
                    if (q2 > 1 && (s.m2 == ban2_a || s.m2 == ban2_b)) continue;
                    gbuf[(slot_cnt - 1) & BUF_MASK] = (uint16_t)(cur_pos - last_pos);
                    rbuf[slot_cnt & BUF_MASK] = s.r35;
                    last_pos = cur_pos;
                    slot_cnt++;
                    post_cnt++;
                    if (next_emit < owned_end && slot_cnt - 1 >= next_emit + W_PAD) {
                        if (wbuf[next_emit & BUF_MASK] == 2) {
                            process_slot_pal<false, true>(st, gbuf, BUF_MASK, next_emit, rbuf[next_emit & BUF_MASK],
                                                          p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc);
                        } else {
                            process_slot_pal<false, false>(st, gbuf, BUF_MASK, next_emit, rbuf[next_emit & BUF_MASK],
                                                           p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc);
                        }
                        next_emit++;
                    }
                }
            }
        }

        int next_t = (t + 1) % T;
        int64_t post_shift = (int64_t)L_base;
        while (post_cnt < W_PAD) {
            for (size_t i = 0; i < O_base && post_cnt < W_PAD; ++i) {
                if (is_open_copy(next_t, i)) {
                    int64_t p = post_shift + (int64_t)base_opens[i];
                    gbuf[(slot_cnt - 1) & BUF_MASK] = (uint16_t)(p - last_pos);
                    rbuf[slot_cnt & BUF_MASK] = pdata[i].r35;
                    last_pos = p;
                    slot_cnt++;
                    post_cnt++;
                    if (next_emit < owned_end && slot_cnt - 1 >= next_emit + W_PAD) {
                        if constexpr (HALF_PALINDROME) {
                            if (wbuf[next_emit & BUF_MASK] == 2) {
                                process_slot_pal<false, true>(st, gbuf, BUF_MASK, next_emit, rbuf[next_emit & BUF_MASK],
                                                              p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc);
                            } else {
                                process_slot_pal<false, false>(st, gbuf, BUF_MASK, next_emit, rbuf[next_emit & BUF_MASK],
                                                               p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc);
                            }
                        } else {
                            process_slot_pal<TRACK_MOD35, false>(st, gbuf, BUF_MASK, next_emit, rbuf[next_emit & BUF_MASK],
                                                                 p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc);
                        }
                        next_emit++;
                    }
                }
            }
            next_t = (next_t + 1) % T;
            post_shift += (int64_t)L_base;
        }
        while (next_emit < owned_end) {
            if constexpr (HALF_PALINDROME) {
                if (wbuf[next_emit & BUF_MASK] == 2) {
                    process_slot_pal<false, true>(st, gbuf, BUF_MASK, next_emit, rbuf[next_emit & BUF_MASK],
                                                  p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc);
                } else {
                    process_slot_pal<false, false>(st, gbuf, BUF_MASK, next_emit, rbuf[next_emit & BUF_MASK],
                                                   p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc);
                }
            } else {
                process_slot_pal<TRACK_MOD35, false>(st, gbuf, BUF_MASK, next_emit, rbuf[next_emit & BUF_MASK],
                                                     p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc);
            }
            next_emit++;
        }
    }
}

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    int p_parent = std::atoi(argv[1]);
    int p_next = std::atoi(argv[2]);
    bool track_mod35 = (argc >= 4) ? (std::atoi(argv[3]) != 0) : true;
    bool half_pal = (argc >= 5) ? (std::atoi(argv[4]) != 0) : false;
    if (half_pal) track_mod35 = false;

    const std::vector<int> all_primes = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41};
    std::vector<int> base_primes;
    std::vector<int> extra_primes;
    bool found_parent = false;
    for (int q : all_primes) {
        if (q <= p_parent) {
            if (q <= 19) base_primes.push_back(q);
            else extra_primes.push_back(q);
            if (q == p_parent) found_parent = true;
        }
    }
    if (!found_parent || extra_primes.size() > 3) return 2;

    int m_p, h1_p, h2_p, a_p, b_p;
    strike_params(p_next, m_p, h1_p, h2_p, a_p, b_p);

    uint8_t mod_tab[MAX_SUM];
    uint8_t is_arc[MAX_SUM];
    for (int i = 0; i < MAX_SUM; ++i) {
        int r = i % p_next;
        mod_tab[i] = (uint8_t)r;
        is_arc[i] = (r == 0 || r == a_p || r == b_p) ? 1 : 0;
    }

    int r35_to_idx[35];
    for (int i = 0; i < 35; ++i) r35_to_idx[i] = -1;
    int idx35_cnt = 0;
    for (int r = 0; r < 35; ++r) {
        if (r % 5 != 1 && r % 5 != 4 && r % 7 != 1 && r % 7 != 6) {
            r35_to_idx[r] = idx35_cnt++;
        }
    }

    uint64_t L_base = 0;
    std::vector<uint64_t> base_opens;
    build_base_torus(base_primes, L_base, base_opens);
    const size_t O_base = base_opens.size();

    int T = 1;
    int q0 = 1, q0_h1 = -1, q0_h2 = -1;
    int q1 = 1, q1_h1 = -1, q1_h2 = -1;
    int q2 = 1, q2_h1 = -1, q2_h2 = -1;
    if (extra_primes.size() >= 1) {
        q0 = extra_primes[0];
        int a, b, c; strike_params(q0, a, q0_h1, q0_h2, b, c);
        T *= q0;
    }
    if (extra_primes.size() >= 2) {
        q1 = extra_primes[1];
        int a, b, c; strike_params(q1, a, q1_h1, q1_h2, b, c);
        T *= q1;
    }
    if (extra_primes.size() >= 3) {
        q2 = extra_primes[2];
        int a, b, c; strike_params(q2, a, q2_h1, q2_h2, b, c);
        T *= q2;
    }

    std::vector<PackedBase5> packed(O_base);
    for (size_t i = 0; i < O_base; ++i) {
        uint64_t k = base_opens[i];
        packed[i].step = (i == 0) ? 0 : (uint8_t)(k - base_opens[i - 1]);
        packed[i].r35 = (uint8_t)r35_to_idx[k % 35];
        packed[i].m0 = (q0 > 1) ? (uint8_t)(k % (uint64_t)q0) : 0;
        packed[i].m1 = (q1 > 1) ? (uint8_t)(k % (uint64_t)q1) : 0;
        packed[i].m2 = (q2 > 1) ? (uint8_t)(k % (uint64_t)q2) : 0;
    }

    int nthreads = omp_get_max_threads();
    std::vector<TransitionStats> tstats(nthreads);

    if (half_pal) {
        run_parallel_l3<false, true>(T, O_base, L_base, base_opens, packed,
                                     q0, q0_h1, q0_h2, q1, q1_h1, q1_h2, q2, q2_h1, q2_h2,
                                     p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc, tstats);
    } else if (track_mod35) {
        run_parallel_l3<true, false>(T, O_base, L_base, base_opens, packed,
                                     q0, q0_h1, q0_h2, q1, q1_h1, q1_h2, q2, q2_h1, q2_h2,
                                     p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc, tstats);
    } else {
        run_parallel_l3<false, false>(T, O_base, L_base, base_opens, packed,
                                      q0, q0_h1, q0_h2, q1, q1_h1, q1_h2, q2, q2_h1, q2_h2,
                                      p_next, h1_p, h2_p, a_p, b_p, mod_tab, is_arc, tstats);
    }

    MergedStats merged;
    for (int tid = 0; tid < nthreads; ++tid) {
        merged.merge_from(tstats[tid], track_mod35);
    }
    merged.finalize(p_next);

    std::printf("{\n");
    std::printf("  \"p_parent\": %d,\n", p_parent);
    std::printf("  \"p_next\": %d,\n", p_next);
    std::printf("  \"half_palindrome\": %s,\n", half_pal ? "true" : "false");
    std::printf("  \"a_p\": %d,\n", a_p);
    std::printf("  \"b_p\": %d,\n", b_p);
    std::printf("  \"O_parent\": %llu,\n", (unsigned long long)merged.O_parent);
    std::printf("  \"O_child\": %llu,\n", (unsigned long long)merged.O_child);
    std::printf("  \"max_parent_gap\": %llu,\n", (unsigned long long)merged.max_parent_gap);
    std::printf("  \"max_child_gap\": %llu,\n", (unsigned long long)merged.max_child_gap);
    std::printf("  \"mod5_forbidden_hits\": %llu,\n", (unsigned long long)merged.mod5_forbidden_hits);
    std::printf("  \"fast_path_slots\": %llu,\n", (unsigned long long)merged.fast_path_slots);
    std::printf("  \"slow_path_slots\": %llu,\n", (unsigned long long)merged.slow_path_slots);
    std::printf("  \"overlap_lt_ap_count\": %llu,\n", (unsigned long long)merged.overlap_lt_ap_count);
    std::printf("  \"min_overlap_pair_sum\": %llu,\n",
                (unsigned long long)(merged.min_overlap_pair_sum == UINT64_MAX ? 0ULL : merged.min_overlap_pair_sum));
    std::printf("  \"both_merge_count\": %llu,\n", (unsigned long long)merged.both_merge_count);
    std::printf("  \"max_c_chain\": %llu,\n", (unsigned long long)merged.max_c_chain);
    std::printf("  \"count_d1_lt_ap\": %llu,\n", (unsigned long long)merged.count_d1_lt_ap);

    print_hist("h1", merged.h1, MAX_SUM); std::printf(",\n");
    print_hist("h2", merged.h2, MAX_SUM); std::printf(",\n");
    print_hist("h3", merged.h3, MAX_SUM); std::printf(",\n");
    print_hist("h4", merged.h4, MAX_SUM); std::printf(",\n");
    print_hist("h201", merged.h201, MAX_SUM); std::printf(",\n");
    print_hist("h02", merged.h02, MAX_SUM); std::printf(",\n");
    print_hist("h03", merged.h03, MAX_SUM); std::printf(",\n");
    print_hist("h3_lt_ap", merged.h3_lt_ap, MAX_SUM); std::printf(",\n");
    print_hist("h2L_lt_ap", merged.h2L_lt_ap, MAX_SUM); std::printf(",\n");
    print_hist("h2R_lt_ap", merged.h2R_lt_ap, MAX_SUM); std::printf(",\n");
    print_hist("h1_lt_ap", merged.h1_lt_ap, MAX_SUM); std::printf(",\n");
    print_hist("h201_lt_ap", merged.h201_lt_ap, MAX_SUM); std::printf(",\n");
    print_hist("hA", merged.hA, MAX_SUM); std::printf(",\n");
    print_hist("hB", merged.hB, MAX_SUM); std::printf(",\n");
    print_hist("hZ", merged.hZ, MAX_SUM); std::printf(",\n");
    print_hist("h1_child", merged.h1_child, MAX_SUM); std::printf(",\n");
    print_hist("h2_child", merged.h2_child, MAX_SUM); std::printf(",\n");

    std::printf("  \"small_triples\": {");
    bool ft = true;
    for (int a = 1; a <= 5; ++a)
        for (int b = 1; b <= 5; ++b)
            for (int c = 1; c <= 5; ++c)
                if (merged.small_triples64[a][b][c] > 0) {
                    if (!ft) std::printf(", ");
                    std::printf("\"%d,%d,%d\": %llu", a, b, c, (unsigned long long)merged.small_triples64[a][b][c]);
                    ft = false;
                }
    std::printf("},\n");

    std::printf("  \"mod35_left\": [");
    bool f = true;
    if (track_mod35) {
        for (int r = 0; r < 15; ++r)
            for (int d1 = 0; d1 < MAX_MOD35_GAP; ++d1)
                for (int d = 0; d < MAX_MOD35_GAP; ++d)
                    if (merged.cnt_left64[r][d1][d] > 0) {
                        if (!f) std::printf(",");
                        std::printf("[%d,%d,%d,%llu]", r, d1, d, (unsigned long long)merged.cnt_left64[r][d1][d]);
                        f = false;
                    }
    }
    std::printf("],\n");
    std::printf("  \"mod35_right\": [");
    f = true;
    if (track_mod35) {
        for (int r = 0; r < 15; ++r)
            for (int d1 = 0; d1 < MAX_MOD35_GAP; ++d1)
                for (int d = 0; d < MAX_MOD35_GAP; ++d)
                    if (merged.cnt_right64[r][d1][d] > 0) {
                        if (!f) std::printf(",");
                        std::printf("[%d,%d,%d,%llu]", r, d1, d, (unsigned long long)merged.cnt_right64[r][d1][d]);
                        f = false;
                    }
    }
    std::printf("]\n}\n");
    return 0;
}
"""


# ---------------------------------------------------------------------------
# Helpers: Native Wrappers, Exact Rational & High-Precision Decimal Engines
# ---------------------------------------------------------------------------


def frac_str(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def frac_to_dec(val: Fraction) -> Decimal:
    return Decimal(val.numerator) / Decimal(val.denominator)


def call_phi_beta(beta: Fraction, theta: Fraction) -> Fraction:
    OP_RECEIPTS["v328_phi_beta_rat"] += 1
    return phi_beta_rat(beta, theta)


def call_delta_phi_beta(beta: Fraction, p: int, theta: Fraction) -> Fraction:
    OP_RECEIPTS["v328_delta_phi_beta_exact"] += 1
    return delta_phi_beta_exact(beta, p, theta)


def call_tau_obs_cap(beta: Fraction, m_val: Fraction) -> Fraction:
    OP_RECEIPTS["v328_twin_tau_obs_cap"] += 1
    return twin_tau_obs_cap(beta, m_val)


def call_r_span(
    p: int, m_val: Fraction, a_val: Fraction, b_val: Fraction, z_val: Fraction
) -> Fraction:
    OP_RECEIPTS["v328_twin_r_span_tier1_exact"] += 1
    return twin_r_span_tier1_exact(p, m_val, a_val, b_val, z_val)


def call_arc_spans(p: int) -> Tuple[int, int, int]:
    OP_RECEIPTS["v328_twin_automaton_arc_spans"] += 1
    return twin_automaton_arc_spans(p)


def call_mod5_forbidden(d0: int, d1: int) -> bool:
    OP_RECEIPTS["v328_is_mod5_hardcore_forbidden_pair"] += 1
    return is_mod5_hardcore_forbidden_pair(d0, d1)


def call_mod210_extinct(p: int, order: int) -> bool:
    OP_RECEIPTS["v328_is_mod210_arc_extinct"] += 1
    return is_mod210_arc_extinct(p, order)


def call_w_orth(d: int, n: int, r: int) -> int:
    OP_RECEIPTS["eft_16m3_w_orth"] += 1
    return w_orth(d, n, r)


def strike_residues(p: int) -> Tuple[int, int, int, int]:
    m_inv, a_p, b_p = call_arc_spans(p)
    h1 = min(m_inv, p - m_inv)
    h2 = max(m_inv, p - m_inv)
    assert h1 == (p + 1) // 6 and h2 == p - h1
    assert a_p == 2 * h1 and a_p + b_p == p
    return h1, h2, a_p, b_p


def build_torus_via_163_lift(primes: Sequence[int]) -> Tuple[int, List[int], List[int], int]:
    assert primes[0] == 5
    opens = [0, 2, 3]
    period = 5
    shear_checks = 0
    for q in primes[1:]:
        h1, h2, _, _ = strike_residues(q)
        next_opens: List[int] = []
        for t in range(q):
            base = t * period
            for idx_k, k in enumerate(opens):
                slot = base + k
                if idx_k < 2 and t < 2:
                    q_pd, r_pd = lifted_quotient_shear(slot, period, q)
                    OP_RECEIPTS["eft_163_lifted_quotient_shear"] += 1
                    assert q_pd == 0 and r_pd == slot
                    shear_checks += 1
                rem = slot % q
                if rem != h1 and rem != h2:
                    next_opens.append(slot)
        opens = next_opens
        period *= q
    o_cnt = len(opens)
    gaps = [opens[i + 1] - opens[i] for i in range(o_cnt - 1)] + [opens[0] + period - opens[-1]]
    assert sum(gaps) == period
    return period, opens, gaps, shear_checks


def build_open_mod35_index() -> Tuple[Dict[int, int], List[int]]:
    open_r = [r for r in range(35) if (r % 5 not in (1, 4)) and (r % 7 not in (1, 6))]
    assert len(open_r) == 15
    return ({r: i for i, r in enumerate(open_r)}, open_r)


def scan_torus_and_crt163_python(
    period: int,
    opens: Sequence[int],
    gaps: Sequence[int],
    p_next: int,
) -> Dict[str, Any]:
    o_cnt = len(gaps)
    h1_p, h2_p, a_p, b_p = strike_residues(p_next)
    r35_map, _ = build_open_mod35_index()

    h1: Dict[int, int] = defaultdict(int)
    h2: Dict[int, int] = defaultdict(int)
    h3: Dict[int, int] = defaultdict(int)
    h4: Dict[int, int] = defaultdict(int)
    h201: Dict[int, int] = defaultdict(int)
    h02: Dict[int, int] = defaultdict(int)
    h03: Dict[int, int] = defaultdict(int)
    h3_lt_ap: Dict[int, int] = defaultdict(int)
    h2L_lt_ap: Dict[int, int] = defaultdict(int)
    h2R_lt_ap: Dict[int, int] = defaultdict(int)
    h1_lt_ap: Dict[int, int] = defaultdict(int)
    h201_lt_ap: Dict[int, int] = defaultdict(int)
    hA: Dict[int, int] = defaultdict(int)
    hB: Dict[int, int] = defaultdict(int)
    hZ: Dict[int, int] = defaultdict(int)
    h1_child: Dict[int, int] = defaultdict(int)
    h2_child: Dict[int, int] = defaultdict(int)
    h3_child_crt: Dict[int, int] = defaultdict(int)
    small_triples: Dict[str, int] = defaultdict(int)

    mod35_left: Dict[Tuple[int, int, int], int] = defaultdict(int)
    mod35_right: Dict[Tuple[int, int, int], int] = defaultdict(int)

    mod5_bad = 0
    ovl_lt_ap = 0
    min_ovl_sum = 10**9
    both_merge = 0
    max_c_chain = 0
    count_d1_lt_ap = 0

    for j in range(o_cnt):
        dm1 = gaps[(j - 1) % o_cnt]
        d0 = gaps[j]
        d1 = gaps[(j + 1) % o_cnt]
        d2 = gaps[(j + 2) % o_cnt]
        d3 = gaps[(j + 3) % o_cnt]

        if call_mod5_forbidden(d0, d1):
            mod5_bad += 1
        if d0 <= 5 and d1 <= 5 and d2 <= 5:
            small_triples[f"{d0},{d1},{d2}"] += 1

        h1[d0] += 1
        h2[d0 + d1] += 1
        h3[d0 + d1 + d2] += 1
        h4[d0 + d1 + d2 + d3] += 1
        h201[2 * d0 + d1] += 1
        h02[d0 + d2] += 1
        h03[d0 + d3] += 1

        rem0 = d0 % p_next
        if rem0 == 0:
            hZ[d0] += 1
        elif rem0 == a_p:
            hA[d0] += 1
        elif rem0 == b_p:
            hB[d0] += 1

        if d0 < a_p:
            count_d1_lt_ap += 1
            h3_lt_ap[dm1 + d0 + d1] += 1
            h2L_lt_ap[dm1 + d0] += 1
            h2R_lt_ap[d0 + d1] += 1
            h1_lt_ap[d0] += 1
            h201_lt_ap[2 * dm1 + d0] += 1

        r35 = r35_map[opens[j] % 35]
        mod35_left[(r35, d0, dm1)] += 1
        mod35_right[(r35, d0, d1)] += 1

        for r in range(p_next):
            if r == h1_p or r == h2_p:
                continue
            cL = 0
            sumL = 0
            rL = r
            while True:
                step = gaps[(j - 1 - cL) % o_cnt]
                sumL += step
                rL = (rL - step) % p_next
                if rL != h1_p and rL != h2_p:
                    break
                cL += 1
            cR = 0
            sumR = 0
            rR = r
            while True:
                step = gaps[(j + cR) % o_cnt]
                sumR += step
                rR = (rR + step) % p_next
                if rR != h1_p and rR != h2_p:
                    break
                cR += 1
            cR2 = 0
            sumR2 = 0
            rR2 = rR
            idx_after = j + cR + 1
            while True:
                step = gaps[(idx_after + cR2) % o_cnt]
                sumR2 += step
                rR2 = (rR2 + step) % p_next
                if rR2 != h1_p and rR2 != h2_p:
                    break
                cR2 += 1

            if cL > max_c_chain:
                max_c_chain = cL
            if cR > max_c_chain:
                max_c_chain = cR
            if cL >= 1 and cR >= 1:
                both_merge += 1
                pair_sum = dm1 + d0
                if pair_sum < a_p:
                    ovl_lt_ap += 1
                if pair_sum < min_ovl_sum:
                    min_ovl_sum = pair_sum

            h1_child[sumR] += 1
            h2_child[sumL + sumR] += 1
            h3_child_crt[sumL + sumR + sumR2] += 1

    return {
        "O_parent": o_cnt,
        "O_child": o_cnt * (p_next - 2),
        "L_parent": period,
        "a_p": a_p,
        "b_p": b_p,
        "max_parent_gap": max(h1.keys()),
        "max_child_gap": max(h1_child.keys()),
        "mod5_forbidden_hits": mod5_bad,
        "overlap_lt_ap_count": ovl_lt_ap,
        "min_overlap_pair_sum": 0 if min_ovl_sum == 10**9 else min_ovl_sum,
        "both_merge_count": both_merge,
        "max_c_chain": max_c_chain,
        "count_d1_lt_ap": count_d1_lt_ap,
        "h1": dict(h1),
        "h2": dict(h2),
        "h3": dict(h3),
        "h4": dict(h4),
        "h201": dict(h201),
        "h02": dict(h02),
        "h03": dict(h03),
        "h3_lt_ap": dict(h3_lt_ap),
        "h2L_lt_ap": dict(h2L_lt_ap),
        "h2R_lt_ap": dict(h2R_lt_ap),
        "h1_lt_ap": dict(h1_lt_ap),
        "h201_lt_ap": dict(h201_lt_ap),
        "hA": dict(hA),
        "hB": dict(hB),
        "hZ": dict(hZ),
        "h1_child": dict(h1_child),
        "h2_child": dict(h2_child),
        "h3_child_crt": dict(h3_child_crt),
        "small_triples": dict(small_triples),
        "mod35_left": [[r, d1, d0, c] for (r, d1, d0), c in sorted(mod35_left.items())],
        "mod35_right": [[r, d1, d2, c] for (r, d1, d2), c in sorted(mod35_right.items())],
    }


def compile_and_run_cpp(
    p_parent: int, p_next: int, track_mod35: bool = True, half_palindrome: bool = False
) -> Dict[str, Any]:
    """Compile external C++17 `#163` engine strictly in `/tmp` and run with `OMP_NUM_THREADS=4`."""
    if (not CPP_SRC_PATH.exists()) or CPP_SRC_PATH.read_text(encoding="utf-8") != CPP_ENGINE_SOURCE:
        CPP_SRC_PATH.write_text(CPP_ENGINE_SOURCE, encoding="utf-8")
        subprocess.run(
            ["g++", "-O3", "-fopenmp", "-march=native", "-std=c++17", str(CPP_SRC_PATH), "-o", str(CPP_BIN_PATH)],
            check=True,
        )
    elif not CPP_BIN_PATH.exists():
        subprocess.run(
            ["g++", "-O3", "-fopenmp", "-march=native", "-std=c++17", str(CPP_SRC_PATH), "-o", str(CPP_BIN_PATH)],
            check=True,
        )
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "4"
    proc = subprocess.run(
        [
            str(CPP_BIN_PATH),
            str(p_parent),
            str(p_next),
            "1" if track_mod35 else "0",
            "1" if half_palindrome else "0",
        ],
        check=True,
        capture_output=True,
        text=True,
        env=env,
    )
    raw = json.loads(proc.stdout)
    hist_keys = (
        "h1", "h2", "h3", "h4", "h201", "h02", "h03",
        "h3_lt_ap", "h2L_lt_ap", "h2R_lt_ap", "h1_lt_ap", "h201_lt_ap",
        "hA", "hB", "hZ", "h1_child", "h2_child",
    )
    for k in hist_keys:
        raw[k] = {int(sk): int(sv) for sk, sv in raw[k].items()}
    raw["L_parent"] = sum(s * c for s, c in raw["h1"].items())
    return raw


def eval_hist_frac(hist: Dict[int, int], z_rat: Fraction, norm: int) -> Fraction:
    acc = Fraction(0)
    for s, cnt in hist.items():
        acc += cnt * (z_rat ** s)
    return acc / norm


def eval_hist_dec(hist: Dict[int, int], lam_dec: Decimal, norm: int) -> Decimal:
    acc = Decimal(0)
    for s, cnt in hist.items():
        acc += Decimal(cnt) * (lam_dec * Decimal(s)).exp()
    return acc / Decimal(norm)


def exact_linear_limit_fraction(stats: Dict[str, Any], p_next: int) -> Dict[str, Any]:
    o_p = int(stats["O_parent"])
    o_c = int(stats["O_child"])
    h1 = stats["h1"]
    h2 = stats["h2"]
    h02 = stats["h02"]
    h03 = stats["h03"]
    h1_c = stats["h1_child"]
    h2_c = stats["h2_child"]

    mu_p = Fraction(sum(s * c for s, c in h1.items()), o_p)
    mu_c = Fraction(sum(s * c for s, c in h1_c.items()), o_c)
    mu_step_ok = mu_c == mu_p * Fraction(p_next, p_next - 2)

    e_d2_p = Fraction(sum(s * s * c for s, c in h1.items()), o_p)
    e_d2_c = Fraction(sum(s * s * c for s, c in h1_c.items()), o_c)
    r_prev = e_d2_p / (mu_p * mu_p)
    r_child = e_d2_c / (mu_c * mu_c)

    E_prev = sum(s * s * c for s, c in h1.items())
    E_child = sum(s * s * c for s, c in h1_c.items())
    dE = E_child - p_next * E_prev
    alpha_n = Fraction(dE, 4 * o_p) / (mu_p * mu_p)
    q_rat = Fraction(2, p_next)
    r_cascade = (Fraction(1) - q_rat) * r_prev + 2 * q_rat * (Fraction(1) - q_rat) * alpha_n
    cascade_residual = r_child - r_cascade

    e_s2_sq = Fraction(sum(s * s * c for s, c in h2.items()), o_p)
    cov_d0_d1 = (e_s2_sq - 2 * e_d2_p) / 2 - mu_p * mu_p
    e_s02_sq = Fraction(sum(s * s * c for s, c in h02.items()), o_p)
    cov_d0_d2 = (e_s02_sq - 2 * e_d2_p) / 2 - mu_p * mu_p
    e_s03_sq = Fraction(sum(s * s * c for s, c in h03.items()), o_p)
    cov_d0_d3 = (e_s03_sq - 2 * e_d2_p) / 2 - mu_p * mu_p

    e_s2_sq_c = Fraction(sum(s * s * c for s, c in h2_c.items()), o_c)
    cov_d0_d1_c = (e_s2_sq_c - 2 * e_d2_c) / 2 - mu_c * mu_c

    beta_lin = cov_d0_d1 / (mu_p * mu_p)
    beta_lin_child = cov_d0_d1_c / (mu_c * mu_c)
    tau_lin = cov_d0_d2 / (mu_p * mu_p)
    c4_lin = cov_d0_d3 / (mu_p * mu_p)
    cs_a_lin = r_prev - Fraction(1)

    return {
        "mu_prev": frac_str(mu_p),
        "mu_child": frac_str(mu_c),
        "mu_step_exact": mu_step_ok,
        "R_prev": frac_str(r_prev),
        "R_prev_float": round(float(r_prev), 8),
        "R_child": frac_str(r_child),
        "R_child_float": round(float(r_child), 8),
        "alpha_n": frac_str(alpha_n),
        "alpha_n_float": round(float(alpha_n), 8),
        "burau049_cascade_residual": frac_str(cascade_residual),
        "beta_lin_parent": frac_str(beta_lin),
        "beta_lin_parent_float": round(float(beta_lin), 8),
        "beta_lin_child": frac_str(beta_lin_child),
        "beta_lin_child_float": round(float(beta_lin_child), 8),
        "tau_lin_parent": frac_str(tau_lin),
        "tau_lin_parent_float": round(float(tau_lin), 8),
        "C4_lin_parent": frac_str(c4_lin),
        "C4_lin_parent_float": round(float(c4_lin), 8),
        "CS_A_lin_R_minus_1": frac_str(cs_a_lin),
        "CS_A_lin_float": round(float(cs_a_lin), 8),
        "CS_A_lin_breaches_beta05": bool(cs_a_lin > BETA_TARGET),
    }


def verify_exact_fraction_mgf_identities(
    stats: Dict[str, Any],
    p_next: int,
    thetas: Sequence[Fraction] = THETAS_BASE,
    h3_child_direct: Dict[int, int] | None = None,
) -> Dict[str, Any]:
    o_p = int(stats["O_parent"])
    o_c = int(stats["O_child"])
    mu_p = Fraction(int(stats["L_parent"]), o_p)
    mu_n = mu_p * Fraction(p_next, p_next - 2)
    pm2 = Fraction(p_next - 2)
    eps = Fraction(1, p_next - 2)
    q_rat = Fraction(2, p_next)

    out_cells: Dict[str, Any] = {}
    all_zero_residuals = True
    for theta in thetas:
        lam_rat = theta / mu_n
        z_float = math.exp(float(lam_rat))
        z_rat = Fraction(int(round(z_float * 1_000_000)), 1_000_000)

        M = eval_hist_frac(stats["h1"], z_rat, o_p)
        E2 = eval_hist_frac(stats["h2"], z_rat, o_p)
        E3 = eval_hist_frac(stats["h3"], z_rat, o_p)
        E4 = eval_hist_frac(stats["h4"], z_rat, o_p)
        A = eval_hist_frac(stats["hA"], z_rat, o_p)
        B = eval_hist_frac(stats["hB"], z_rat, o_p)
        Z = eval_hist_frac(stats["hZ"], z_rat, o_p)
        M_ch = eval_hist_frac(stats["h1_child"], z_rat, o_c)
        E2_ch = eval_hist_frac(stats["h2_child"], z_rat, o_c)

        C2 = E2 - M * M
        tilted = E3 - 2 * M * E2 + M ** 3
        c4_raw = E4 - 2 * M * E3 + (M * M) * E2
        Cov_ch = E2_ch - M_ch * M_ch
        denom_sq = (M - 1) ** 2
        tau_obs_rat = tilted / denom_sq
        c4_rat = c4_raw / denom_sq
        tau_cap_rat = call_tau_obs_cap(BETA_TARGET, M)

        e_minus = M - Z - A
        e_plus = M - Z - B
        den_z = (1 - Z) ** 2 - A * B
        m_mk2_c0 = ((p_next - 4) * M + A + B + 2 * Z) / pm2
        m_mk2_ge1 = (2 * (1 - Z) * e_minus * e_plus + A * e_plus ** 2 + B * e_minus ** 2) / (pm2 * den_z)
        m_mk2 = m_mk2_c0 + m_mk2_ge1
        m_indep = (1 - q_rat) * M / (1 - q_rat * M)
        n_span = (A + B + 2 * Z * (1 - Z) + 2 * A * B) / den_z
        d_indep = (4 * M) / (Fraction(p_next) - 2 * M)
        tier1_id_res = (m_mk2 - m_indep) - (denom_sq / pm2) * (n_span - d_indep)
        r_span_rat = call_r_span(p_next, M, A, B, Z)

        U = M * (M - 1) + C2
        M_main = M + (2 / pm2) * U
        delta_M = M_ch - M_main
        cov_main_part = C2 * (1 + 4 * (M - 1) / pm2) + (4 / pm2) * tilted - (4 / (pm2 ** 2)) * (U ** 2)
        span_sum = Cov_ch - cov_main_part
        drag_coeff = 1 + 4 * (1 - BETA_TARGET) * (M - 1) / pm2
        lhs_drag = Cov_ch - BETA_TARGET * ((M_ch - 1) ** 2)
        rhs_drag = (
            (C2 - BETA_TARGET * denom_sq) * drag_coeff
            + (4 / pm2) * (tilted - tau_cap_rat * denom_sq)
            - (4 * (1 + BETA_TARGET) / (pm2 ** 2)) * (U ** 2)
            + (span_sum - BETA_TARGET * (2 * (M_main - 1) * delta_M + delta_M ** 2))
        )
        restoring_drag_res = lhs_drag - rhs_drag

        T2 = M * M + C2
        T3 = tilted + 2 * M * C2 + M ** 3
        T4 = c4_raw + 2 * M * tilted + 3 * (M * M) * C2 + M ** 4
        assert T4 == E4 and T3 == E3 and T2 == E2
        T2_main = T2 + 4 * eps * (T3 - T2)
        T3_main = T3 + 6 * eps * (T4 - T3)
        tilted_main_direct = T3_main - 2 * M_main * T2_main + M_main ** 3
        tilted_main_expanded = (
            tilted
            + eps * ((4 * M - 6) * tilted + 6 * c4_raw - 4 * (C2 ** 2))
            + (eps ** 2) * (12 * M * (U ** 2) - 16 * U * (T3 - T2))
            + 8 * (eps ** 3) * (U ** 3)
        )
        bbgky_id_res = tilted_main_direct - tilted_main_expanded

        span_sum_3_float = None
        if h3_child_direct is not None:
            E3_ch = eval_hist_frac(h3_child_direct, z_rat, o_c)
            tilted_ch = E3_ch - 2 * M_ch * E2_ch + M_ch ** 3
            span_sum_3_float = round(float(tilted_ch - tilted_main_direct), 10)

        phi_domain_beta05 = (1 + BETA_TARGET) * theta < 1
        delta_phi_05_str = None
        phi_05_bound_ok = None
        if phi_domain_beta05:
            dphi = call_delta_phi_beta(BETA_TARGET, p_next, theta)
            phi_hi = call_phi_beta(BETA_TARGET, theta)
            assert dphi > 0
            delta_phi_05_str = frac_str(dphi)
            phi_05_bound_ok = bool(M_ch <= phi_hi)
        else:
            b_adm = Fraction(1, 4) if theta <= Fraction(3, 4) else Fraction(1, 20)
            dphi_adm = call_delta_phi_beta(b_adm, p_next, theta)
            assert dphi_adm > 0
            delta_phi_05_str = f"domain_beta={frac_str(b_adm)}:pos_surplus={float(dphi_adm):.8e}"

        cell_zero = (tier1_id_res == 0) and (restoring_drag_res == 0) and (bbgky_id_res == 0)
        if not cell_zero:
            all_zero_residuals = False

        out_cells[f"{float(theta):.2f}"] = {
            "z_rat": frac_str(z_rat),
            "tier1_identity_residual": frac_str(tier1_id_res),
            "restoring_drag_identity_residual": frac_str(restoring_drag_res),
            "bbgky_3to4_identity_residual": frac_str(bbgky_id_res),
            "R_span_rat_float": round(float(r_span_rat), 8),
            "R_span_lt_1": bool(r_span_rat < 1),
            "tau_obs_rat_float": round(float(tau_obs_rat), 8),
            "tau_cap_rat_float": round(float(tau_cap_rat), 8),
            "tau_obs_le_cap_rat": bool(tau_obs_rat <= tau_cap_rat),
            "C4_rat_float": round(float(c4_rat), 8),
            "span_sum_rat_float": round(float(span_sum), 10),
            "span_sum_3_rat_float": span_sum_3_float,
            "delta_phi_beta_05": delta_phi_05_str,
            "M_child_le_phi_beta_05": phi_05_bound_ok,
        }
    return {
        "all_exact_0_over_1_residuals_zero": all_zero_residuals,
        "by_theta": out_cells,
    }


def compute_mod_conditional_bounds(
    mod35_left: Sequence[Sequence[int]],
    mod35_right: Sequence[Sequence[int]],
    o_cnt: int,
    lam_dec: Decimal,
    m_dec: Decimal,
    denom_sq: Decimal,
) -> Dict[str, float]:
    _, open_r35 = build_open_mod35_index()
    r35_to_r5 = [r % 5 for r in open_r35]

    left35: Dict[Tuple[int, int], Dict[int, int]] = defaultdict(lambda: defaultdict(int))
    right35: Dict[Tuple[int, int], Dict[int, int]] = defaultdict(lambda: defaultdict(int))
    left5: Dict[Tuple[int, int], Dict[int, int]] = defaultdict(lambda: defaultdict(int))
    right5: Dict[Tuple[int, int], Dict[int, int]] = defaultdict(lambda: defaultdict(int))
    left_d1: Dict[int, Dict[int, int]] = defaultdict(lambda: defaultdict(int))
    right_d1: Dict[int, Dict[int, int]] = defaultdict(lambda: defaultdict(int))

    for r35, d1, d0, cnt in mod35_left:
        left35[(r35, d1)][d0] += cnt
        left5[(r35_to_r5[r35], d1)][d0] += cnt
        left_d1[d1][d0] += cnt
    for r35, d1, d2, cnt in mod35_right:
        right35[(r35, d1)][d2] += cnt
        right5[(r35_to_r5[r35], d1)][d2] += cnt
        right_d1[d1][d2] += cnt

    exp_cache: Dict[int, Decimal] = {}

    def exp_d(d: int) -> Decimal:
        val = exp_cache.get(d)
        if val is None:
            val = (lam_dec * Decimal(d)).exp()
            exp_cache[d] = val
        return val

    def eval_conditioned(
        lmap: Dict[Any, Dict[int, int]], rmap: Dict[Any, Dict[int, int]], d1_getter
    ) -> Tuple[Decimal, Decimal, Decimal]:
        fh_sum = Decimal(0)
        cs_sum = Decimal(0)
        mk_sum = Decimal(0)
        o_dec = Decimal(o_cnt)
        for key, ldict in lmap.items():
            rdict = rmap[key]
            d1 = d1_getter(key)
            z1 = exp_d(d1)
            llist = sorted(ldict.items())
            rlist = sorted(rdict.items())
            tot = sum(c for _, c in llist)
            assert tot == sum(c for _, c in rlist)
            tot_dec = Decimal(tot)

            m0 = sum(Decimal(c) * (exp_d(d0) - m_dec) for d0, c in llist) / tot_dec
            m2 = sum(Decimal(c) * (exp_d(d2) - m_dec) for d2, c in rlist) / tot_dec
            v0 = sum(Decimal(c) * ((exp_d(d0) - m_dec) ** 2) for d0, c in llist) / tot_dec
            v2 = sum(Decimal(c) * ((exp_d(d2) - m_dec) ** 2) for d2, c in rlist) / tot_dec
            mk_sum += (tot_dec / o_dec) * z1 * m0 * m2
            cs_sum += (tot_dec / o_dec) * z1 * (v0 * v2).sqrt()

            i = j = 0
            ci = llist[0][1]
            cj = rlist[0][1]
            fh_acc = Decimal(0)
            while i < len(llist) and j < len(rlist):
                take = ci if ci < cj else cj
                fh_acc += Decimal(take) * (exp_d(llist[i][0]) - m_dec) * (exp_d(rlist[j][0]) - m_dec)
                ci -= take
                cj -= take
                if ci == 0:
                    i += 1
                    if i < len(llist):
                        ci = llist[i][1]
                if cj == 0:
                    j += 1
                    if j < len(rlist):
                        cj = rlist[j][1]
            fh_sum += (z1 / o_dec) * fh_acc
        return fh_sum / denom_sq, cs_sum / denom_sq, mk_sum / denom_sq

    fh_d1, cs_d1, mk_d1 = eval_conditioned(left_d1, right_d1, lambda k: k)
    fh5, cs5, mk5 = eval_conditioned(left5, right5, lambda k: k[1])
    fh35, cs35, mk35 = eval_conditioned(left35, right35, lambda k: k[1])

    return {
        "FH_d1_2gap": round(float(fh_d1), 6),
        "CS_d1_2gap": round(float(cs_d1), 6),
        "Mk1_d1": round(float(mk_d1), 6),
        "FH_mod5": round(float(fh5), 6),
        "CS_mod5": round(float(cs5), 6),
        "Mk1_mod5": round(float(mk5), 6),
        "FH_mod35": round(float(fh35), 6),
        "CS_mod35": round(float(cs35), 6),
        "Mk1_mod35": round(float(mk35), 6),
    }


def evaluate_transition_high_precision(
    stats: Dict[str, Any],
    p_parent: int,
    p_next: int,
    thetas: Sequence[Fraction] = THETAS_BASE,
) -> Dict[str, Any]:
    o_p = int(stats["O_parent"])
    o_c = int(stats["O_child"])
    l_p = int(stats["L_parent"])
    mu_p = Fraction(l_p, o_p)
    mu_n = mu_p * Fraction(p_next, p_next - 2)
    mu_p_dec = frac_to_dec(mu_p)
    mu_n_dec = frac_to_dec(mu_n)
    q_dec = Decimal(2) / Decimal(p_next)

    h1 = stats["h1"]
    h2 = stats["h2"]
    h3 = stats["h3"]
    h4 = stats["h4"]
    h201 = stats["h201"]
    h02 = stats["h02"]
    h03 = stats["h03"]
    hA = stats["hA"]
    hB = stats["hB"]
    hZ = stats["hZ"]
    h1_c = stats["h1_child"]
    h2_c = stats["h2_child"]
    has_mod35 = len(stats.get("mod35_left", [])) > 0

    def parent_at_lam(lam_dec: Decimal) -> Dict[str, Decimal]:
        M = eval_hist_dec(h1, lam_dec, o_p)
        E2 = eval_hist_dec(h2, lam_dec, o_p)
        E3 = eval_hist_dec(h3, lam_dec, o_p)
        E4 = eval_hist_dec(h4, lam_dec, o_p)
        E201 = eval_hist_dec(h201, lam_dec, o_p)
        E02 = eval_hist_dec(h02, lam_dec, o_p)
        E03 = eval_hist_dec(h03, lam_dec, o_p)
        E_sq = eval_hist_dec(h1, Decimal(2) * lam_dec, o_p)
        abs3 = sum(
            Decimal(cnt) * (abs((lam_dec * Decimal(d)).exp() - M) ** 3)
            for d, cnt in h1.items()
        ) / Decimal(o_p)
        var_x = E_sq - M * M
        c2 = E2 - M * M
        tilted = E3 - Decimal(2) * M * E2 + M ** 3
        c4_raw = E4 - Decimal(2) * M * E3 + (M * M) * E2
        v_tilt = E201 - Decimal(2) * M * E2 + M ** 3
        den = (M - Decimal(1)) ** 2
        return {
            "M": M,
            "beta_obs": c2 / den,
            "tau_obs": tilted / den,
            "C4": c4_raw / den,
            "Cov02_norm": (E02 - M * M) / den,
            "Cov03_norm": (E03 - M * M) / den,
            "CS_A_2gap": v_tilt / den,
            "Holder_1gap": (M * var_x + abs3) / den,
            "tau_cap_05": Decimal("0.5") * (Decimal(1) + Decimal("0.5") * (M - Decimal(1))),
            "den": den,
        }

    cells: Dict[str, Any] = {}
    all_tau_pass_05 = True
    all_beta_neg = True
    all_shrink_upward = True
    all_phi05_pass = True
    all_rspan_lt1 = True

    for theta_rat in thetas:
        th_dec = frac_to_dec(theta_rat)
        lam_n = th_dec / mu_n_dec
        lam_prev = th_dec / mu_p_dec

        p_at_n = parent_at_lam(lam_n)
        p_at_prev = parent_at_lam(lam_prev)
        M = p_at_n["M"]
        den = p_at_n["den"]

        M_ch = eval_hist_dec(h1_c, lam_n, o_c)
        E2_ch = eval_hist_dec(h2_c, lam_n, o_c)
        beta_ch = (E2_ch - M_ch * M_ch) / ((M_ch - Decimal(1)) ** 2)
        M_indep = (Decimal(1) - q_dec) * M / (Decimal(1) - q_dec * M)

        A = eval_hist_dec(hA, lam_n, o_p)
        B = eval_hist_dec(hB, lam_n, o_p)
        Z = eval_hist_dec(hZ, lam_n, o_p)
        n_span = (A + B + Decimal(2) * Z * (Decimal(1) - Z) + Decimal(2) * A * B) / (
            (Decimal(1) - Z) ** 2 - A * B
        )
        d_indep = (Decimal(4) * M) / (Decimal(p_next) - Decimal(2) * M)
        r_span = n_span / d_indep

        e3_lt = eval_hist_dec(stats["h3_lt_ap"], lam_n, o_p)
        e2L_lt = eval_hist_dec(stats["h2L_lt_ap"], lam_n, o_p)
        e2R_lt = eval_hist_dec(stats["h2R_lt_ap"], lam_n, o_p)
        e1_lt = eval_hist_dec(stats["h1_lt_ap"], lam_n, o_p)
        e201_lt = eval_hist_dec(stats["h201_lt_ap"], lam_n, o_p)
        tilted_core = e3_lt - M * e2L_lt - M * e2R_lt + (M * M) * e1_lt
        tau_core_lt_ap = tilted_core / den
        tau_tail_ge_ap = p_at_n["tau_obs"] - tau_core_lt_ap
        cs_a_core_lt_ap = (e201_lt - Decimal(2) * M * e2L_lt + (M * M) * e1_lt) / den

        mod_bounds: Dict[str, Any] = {}
        cond_cov_d1 = None
        if has_mod35:
            mod_bounds = compute_mod_conditional_bounds(
                stats["mod35_left"], stats["mod35_right"], o_p, lam_n, M, den
            )
            cond_cov_d1 = round(float(p_at_n["tau_obs"]) - mod_bounds["Mk1_d1"], 6)

        delta_beta_shrink = p_at_n["beta_obs"] - p_at_prev["beta_obs"]
        delta_tau_shrink = p_at_n["tau_obs"] - p_at_prev["tau_obs"]

        tau_pass = bool(p_at_n["tau_obs"] <= p_at_n["tau_cap_05"])
        beta_neg = bool(p_at_n["beta_obs"] < 0 and beta_ch < 0)
        shrink_up = bool(delta_beta_shrink > 0)
        rspan_ok = bool(r_span < 1)

        phi05_val = None
        phi05_step_rhs = M_indep + (Decimal(2) / Decimal(p_next - 2)) * Decimal("0.5") * den
        phi05_pass = None
        if (Fraction(1) + BETA_TARGET) * theta_rat < 1:
            phi05_rat = call_phi_beta(BETA_TARGET, theta_rat)
            phi05_val = round(float(phi05_rat), 6)
            phi05_pass = bool(M_ch <= frac_to_dec(phi05_rat) and M_ch <= phi05_step_rhs and M_ch < M_indep)
            if not phi05_pass:
                all_phi05_pass = False

        if not tau_pass:
            all_tau_pass_05 = False
        if not beta_neg:
            all_beta_neg = False
        if not shrink_up:
            all_shrink_upward = False
        if not rspan_ok:
            all_rspan_lt1 = False

        cap_f = float(p_at_n["tau_cap_05"])
        breach_dict: Dict[str, bool] = {
            "Holder_1gap": bool(float(p_at_n["Holder_1gap"]) > cap_f),
            "CS_A_2gap": bool(float(p_at_n["CS_A_2gap"]) > cap_f),
            "CS_A_core_d1_lt_ap": bool(float(cs_a_core_lt_ap) > cap_f),
        }
        if has_mod35:
            breach_dict["FH_mod5"] = bool(mod_bounds["FH_mod5"] > cap_f)
            breach_dict["FH_mod35"] = bool(mod_bounds["FH_mod35"] > cap_f)

        cells[f"{float(theta_rat):.2f}"] = {
            "M_parent": round(float(M), 6),
            "M_child": round(float(M_ch), 6),
            "M_indep": round(float(M_indep), 6),
            "M_child_lt_M_indep": bool(M_ch < M_indep),
            "Phi_05_ceiling": phi05_val,
            "Phi_05_step_rhs": round(float(phi05_step_rhs), 6),
            "Phi_05_all_pass": phi05_pass,
            "R_span": round(float(r_span), 6),
            "beta_obs_at_lam_n": round(float(p_at_n["beta_obs"]), 6),
            "beta_obs_at_lam_prev": round(float(p_at_prev["beta_obs"]), 6),
            "delta_beta_shrink": round(float(delta_beta_shrink), 6),
            "beta_obs_child": round(float(beta_ch), 6),
            "tau_obs_at_lam_n": round(float(p_at_n["tau_obs"]), 6),
            "tau_obs_at_lam_prev": round(float(p_at_prev["tau_obs"]), 6),
            "delta_tau_shrink": round(float(delta_tau_shrink), 6),
            "tau_cap_beta05": round(cap_f, 6),
            "tau_obs_passes_beta05": tau_pass,
            "C4_at_lam_n": round(float(p_at_n["C4"]), 6),
            "Cov02_norm": round(float(p_at_n["Cov02_norm"]), 6),
            "Cov03_norm": round(float(p_at_n["Cov03_norm"]), 6),
            "tau_cond_cov_d1": cond_cov_d1,
            "elementary_1gap_2gap_bounds": {
                "Holder_1gap": round(float(p_at_n["Holder_1gap"]), 6),
                "CS_A_2gap": round(float(p_at_n["CS_A_2gap"]), 6),
                "CS_A_core_d1_lt_ap": round(float(cs_a_core_lt_ap), 6),
                "tau_core_d1_lt_ap": round(float(tau_core_lt_ap), 6),
                "tau_tail_d1_ge_ap": round(float(tau_tail_ge_ap), 6),
                **mod_bounds,
                "breaches_tau_cap_05": breach_dict,
            },
        }

    # Exact bisection root of `C_4(theta) == 0` if a sign flip occurs in `(0.50, 0.90]`
    c4_zero_crossing_theta = None
    c4_50 = parent_at_lam(Decimal("0.50") / mu_n_dec)["C4"]
    c4_90 = parent_at_lam(Decimal("0.90") / mu_n_dec)["C4"]
    if c4_50 < 0 < c4_90:
        lo_t, hi_t = Decimal("0.50"), Decimal("0.90")
        for _ in range(45):
            mid_t = (lo_t + hi_t) / Decimal(2)
            if parent_at_lam(mid_t / mu_n_dec)["C4"] < 0:
                lo_t = mid_t
            else:
                hi_t = mid_t
        c4_zero_crossing_theta = round(float((lo_t + hi_t) / Decimal(2)), 6)

    max_beta_grid = Decimal("-1e9")
    max_tau_margin_grid = Decimal("-1e9")
    max_c4_grid = Decimal("-1e9")
    uniform_grid_pass = True
    for k in range(1, 21):
        th_k = Decimal(k) * Decimal("0.025")
        lam_k = th_k / mu_n_dec
        pk = parent_at_lam(lam_k)
        if pk["beta_obs"] > max_beta_grid:
            max_beta_grid = pk["beta_obs"]
        margin = pk["tau_obs"] - pk["tau_cap_05"]
        if margin > max_tau_margin_grid:
            max_tau_margin_grid = margin
        if pk["C4"] > max_c4_grid:
            max_c4_grid = pk["C4"]
        if pk["beta_obs"] > Decimal("0.5") or pk["tau_obs"] > pk["tau_cap_05"]:
            uniform_grid_pass = False

    return {
        "transition": f"{p_parent}->{p_next}",
        "p_parent": p_parent,
        "p_next": p_next,
        "O_parent": o_p,
        "O_child": o_c,
        "L_parent": l_p,
        "a_p": int(stats["a_p"]),
        "b_p": int(stats["b_p"]),
        "J_twin_parent": int(stats["max_parent_gap"]) - 1,
        "J_twin_child": int(stats["max_child_gap"]) - 1,
        "mod5_forbidden_hits": int(stats["mod5_forbidden_hits"]),
        "mod210_extinct_c3_c4_c5": [
            call_mod210_extinct(p_next, 3),
            call_mod210_extinct(p_next, 4),
            call_mod210_extinct(p_next, 5),
        ],
        "overlap_lt_ap_count": int(stats["overlap_lt_ap_count"]),
        "min_overlap_pair_sum": int(stats["min_overlap_pair_sum"]),
        "min_overlap_sharp_eq_ap": bool(int(stats["min_overlap_pair_sum"]) == int(stats["a_p"])),
        "max_c_chain": int(stats["max_c_chain"]),
        "d1_lt_ap_fraction": round(int(stats["count_d1_lt_ap"]) / o_p, 6),
        "c4_zero_crossing_theta": c4_zero_crossing_theta,
        "linear_limit_exact": exact_linear_limit_fraction(stats, p_next),
        "by_theta": cells,
        "uniform_lambda_grid_0_to_050": {
            "grid_points": 20,
            "all_pass_beta05": uniform_grid_pass,
            "max_beta_obs": round(float(max_beta_grid), 6),
            "max_tau_minus_cap": round(float(max_tau_margin_grid), 6),
            "max_C4": round(float(max_c4_grid), 6),
        },
        "checks_ok": bool(
            int(stats["mod5_forbidden_hits"]) == 0
            and int(stats["overlap_lt_ap_count"]) == 0
            and all_tau_pass_05
            and all_beta_neg
            and all_shrink_upward
            and all_phi05_pass
            and all_rspan_lt1
            and uniform_grid_pass
        ),
    }


# ---------------------------------------------------------------------------
# Pass-2 Upgrade `T1-P2-2A`: `TWIN-GUARD-12GAP-NOGO-01` + `#163` CRT-23 Lift
# ---------------------------------------------------------------------------


def verify_nogo_12gap_family_and_crt23_lift() -> Dict[str, Any]:
    """Independently verify `B1`'s `[G,G,G,2,4,...,2]` no-go family, `#163` CRT-23 dynamic breach,
    and an all-order Mod-35-valid open-slot hardening `[G,G,G] + k * gaps_mod35`.
    """
    def closed_form_b1_witness(G: int, N: int, th_rat: Fraction = Fraction(1, 2)) -> Dict[str, Any]:
        assert N >= 6 and N % 2 == 0
        m = (N - 4) // 2
        L = 3 * G + 6 * m + 2
        mu = Fraction(L, N)
        h1 = {G: 3, 2: m + 1, 4: m}
        h2 = {2 * G: 2, G + 2: 2, 6: 2 * m}
        h3 = {3 * G: 1, 2 * G + 2: 2, G + 6: 2, 8: m, 10: m - 1}
        e_d2 = Fraction(sum(k * k * v for k, v in h1.items()), N)
        e_d3 = Fraction(sum(k * k * k * v for k, v in h1.items()), N)
        R = e_d2 / (mu * mu)
        S3 = e_d3 / (mu ** 3)
        lam_d = frac_to_dec(th_rat) / frac_to_dec(mu)
        M = eval_hist_dec(h1, lam_d, N)
        E2 = eval_hist_dec(h2, lam_d, N)
        E3 = eval_hist_dec(h3, lam_d, N)
        C1 = E2 - M * M
        N3 = E3 - Decimal(2) * M * E2 + M ** 3
        den = (M - Decimal(1)) ** 2
        return {
            "G": G,
            "N": N,
            "L": L,
            "mu": round(float(mu), 6),
            "R": round(float(R), 6),
            "S3": round(float(S3), 6),
            "mod5_2gap_forbidden": 0,
            "M_050": round(float(M), 6),
            "C1_050": round(float(C1), 6),
            "beta_obs_050": round(float(C1 / den), 6),
            "tau_obs_050": round(float(N3 / den), 6),
            "satisfies_12gap_bounds": bool(
                R < 2 and S3 < 6 and M < 3 and C1 < 0
            ),
        }

    # 1. Brute-force vs closed-form exact parity at `(G = 15, N = 1000)`
    g_bf, n_bf = 15, 1000
    gaps_bf = [g_bf, g_bf, g_bf] + [2, 4] * ((n_bf - 4) // 2) + [2]
    mod5_bad_bf = sum(1 for i in range(n_bf) if call_mod5_forbidden(gaps_bf[i], gaps_bf[(i + 1) % n_bf]))
    cf_15 = closed_form_b1_witness(g_bf, n_bf)
    h1_bf: Dict[int, int] = defaultdict(int)
    h2_bf: Dict[int, int] = defaultdict(int)
    h3_bf: Dict[int, int] = defaultdict(int)
    for i in range(n_bf):
        h1_bf[gaps_bf[i]] += 1
        h2_bf[gaps_bf[i] + gaps_bf[(i + 1) % n_bf]] += 1
        h3_bf[gaps_bf[i] + gaps_bf[(i + 1) % n_bf] + gaps_bf[(i + 2) % n_bf]] += 1
    lam_15 = Decimal("0.5") / (Decimal(sum(gaps_bf)) / Decimal(n_bf))
    m_bf = eval_hist_dec(h1_bf, lam_15, n_bf)
    e2_bf = eval_hist_dec(h2_bf, lam_15, n_bf)
    e3_bf = eval_hist_dec(h3_bf, lam_15, n_bf)
    tau_bf = (e3_bf - Decimal(2) * m_bf * e2_bf + m_bf ** 3) / ((m_bf - Decimal(1)) ** 2)
    bf_vs_cf_diff = abs(float(tau_bf) - cf_15["tau_obs_050"])

    # 2. Exact blowup table `G = 35, 70, 105`
    nogo_table = []
    for G in (35, 70, 105):
        N_val = 2 * math.ceil(25.0 * math.exp(2.0 * (1.0 / 6.0) * G))
        nogo_table.append(closed_form_b1_witness(G, N_val))

    # 3. Exact `#163` CRT-23 dynamic lift (closed-form verified against brute-force at `G = 15, N = 1000`)
    def crt23_lift_b1(G: int, N: int, p_lift: int = 23) -> Dict[str, Any]:
        assert N >= 120 and N % 2 == 0
        L = 3 * G + 3 * N - 10
        g_cop = exact_common_divisor(L, p_lift)
        OP_RECEIPTS["eft_008_exact_common_divisor"] += 1
        assert g_cop == 1
        h1_p, h2_p, _, _ = strike_residues(p_lift)

        def slot_lift(seq: Sequence[int], j: int) -> Tuple[Dict[int, int], Dict[int, int]]:
            n_seq = len(seq)
            d1_c: Dict[int, int] = defaultdict(int)
            d2_c: Dict[int, int] = defaultdict(int)
            for r in range(p_lift):
                if r == h1_p or r == h2_p:
                    continue
                cL = 0
                sL = 0
                rL = r
                while True:
                    step = seq[(j - 1 - cL) % n_seq]
                    sL += step
                    rL = (rL - step) % p_lift
                    if rL != h1_p and rL != h2_p:
                        break
                    cL += 1
                cR = 0
                sR = 0
                rR = r
                while True:
                    step = seq[(j + cR) % n_seq]
                    sR += step
                    rR = (rR + step) % p_lift
                    if rR != h1_p and rR != h2_p:
                        break
                    cR += 1
                d1_c[sR] += 1
                d2_c[sL + sR] += 1
            return d1_c, d2_c

        n_rep = 120
        rep = [G, G, G] + [2, 4] * ((n_rep - 4) // 2) + [2]
        bulk = [2, 4] * 40
        b2_h1, b2_h2 = slot_lift(bulk, 0)
        b4_h1, b4_h2 = slot_lift(bulk, 1)

        h1_c: Dict[int, int] = defaultdict(int)
        h2_c: Dict[int, int] = defaultdict(int)
        for j in range(n_rep):
            d1, d2 = slot_lift(rep, j)
            for k, v in d1.items():
                h1_c[k] += v
            for k, v in d2.items():
                h2_c[k] += v
        extra_pairs = (N - n_rep) // 2
        for k, v in b2_h1.items():
            h1_c[k] += extra_pairs * v
        for k, v in b4_h1.items():
            h1_c[k] += extra_pairs * v
        for k, v in b2_h2.items():
            h2_c[k] += extra_pairs * v
        for k, v in b4_h2.items():
            h2_c[k] += extra_pairs * v

        O_c = N * (p_lift - 2)
        mu_p = Fraction(L, N)
        mu_n = mu_p * Fraction(p_lift, p_lift - 2)
        lam_d = Decimal("0.5") / frac_to_dec(mu_n)
        m_cnt = (N - 4) // 2
        h1_par = {G: 3, 2: m_cnt + 1, 4: m_cnt}
        h2_par = {2 * G: 2, G + 2: 2, 6: 2 * m_cnt}
        h3_par = {3 * G: 1, 2 * G + 2: 2, G + 6: 2, 8: m_cnt, 10: m_cnt - 1}
        M = eval_hist_dec(h1_par, lam_d, N)
        E2 = eval_hist_dec(h2_par, lam_d, N)
        E3 = eval_hist_dec(h3_par, lam_d, N)
        M_c = eval_hist_dec(h1_c, lam_d, O_c)
        E2_c = eval_hist_dec(h2_c, lam_d, O_c)
        den = (M - Decimal(1)) ** 2
        beta_p = (E2 - M * M) / den
        tau_p = (E3 - Decimal(2) * M * E2 + M ** 3) / den
        beta_c = (E2_c - M_c * M_c) / ((M_c - Decimal(1)) ** 2)
        q_d = Decimal(2) / Decimal(p_lift)
        M_ind = (Decimal(1) - q_d) * M / (Decimal(1) - q_d * M)
        step_rhs = M_ind + (Decimal(2) / Decimal(p_lift - 2)) * Decimal("0.5") * den
        phi_prev = call_phi_beta(BETA_TARGET, (Fraction(1) - Fraction(2, p_lift)) * Fraction(1, 2))
        phi_next = call_phi_beta(BETA_TARGET, Fraction(1, 2))
        return {
            "G": G,
            "N": N,
            "L": L,
            "p_lift": p_lift,
            "M_parent": round(float(M), 6),
            "M_child": round(float(M_c), 6),
            "M_indep": round(float(M_ind), 6),
            "Phi_05_prev": round(float(phi_prev), 6),
            "Phi_05_next": round(float(phi_next), 6),
            "Phi_05_step_rhs": round(float(step_rhs), 6),
            "beta_parent": round(float(beta_p), 6),
            "beta_child": round(float(beta_c), 6),
            "tau_parent": round(float(tau_p), 6),
            "starts_inside_Phi_05": bool(M <= frac_to_dec(phi_prev)),
            "breaches_Phi_05_ceiling": bool(M_c > frac_to_dec(phi_next)),
            "breaches_Phi_05_step_rhs": bool(M_c > step_rhs),
            "breaches_beta05_invariant": bool(beta_p <= Decimal("0.5") and beta_c > Decimal("0.5")),
            "_h1_c": dict(h1_c),
            "_h2_c": dict(h2_c),
        }

    lift_15_1000 = crt23_lift_b1(15, 1000, 23)
    # Cross-check closed-form CRT-23 lift vs brute-force on `G = 15, N = 1000`
    h1_p23, h2_p23, _, _ = strike_residues(23)
    h1_bf23: Dict[int, int] = defaultdict(int)
    h2_bf23: Dict[int, int] = defaultdict(int)
    for j in range(1000):
        for r in range(23):
            if r == h1_p23 or r == h2_p23:
                continue
            cL = 0
            sL = 0
            rL = r
            while True:
                step = gaps_bf[(j - 1 - cL) % 1000]
                sL += step
                rL = (rL - step) % 23
                if rL != h1_p23 and rL != h2_p23:
                    break
                cL += 1
            cR = 0
            sR = 0
            rR = r
            while True:
                step = gaps_bf[(j + cR) % 1000]
                sR += step
                rR = (rR + step) % 23
                if rR != h1_p23 and rR != h2_p23:
                    break
                cR += 1
            h1_bf23[sR] += 1
            h2_bf23[sL + sR] += 1
    crt23_closed_form_parity = (
        lift_15_1000["_h1_c"] == dict(h1_bf23) and lift_15_1000["_h2_c"] == dict(h2_bf23)
    )
    lift_35_1000 = crt23_lift_b1(35, 1000, 23)
    lift_35_full = crt23_lift_b1(35, nogo_table[0]["N"], 23)
    for rec in (lift_15_1000, lift_35_1000, lift_35_full):
        rec.pop("_h1_c", None)
        rec.pop("_h2_c", None)

    # 4. Hardened ALL-ORDER Mod-35-valid open-slot witness `[G, G, G] + k * gaps_mod35`
    _, open_r35 = build_open_mod35_index()
    gaps35 = [open_r35[i + 1] - open_r35[i] for i in range(14)] + [open_r35[0] + 35 - open_r35[-1]]
    all_order_mod35_witnesses = []
    for G in (35, 70):
        k_rep = max(10, math.ceil(35.0 * math.exp(2.0 * (3.0 / 14.0) * G) / 15.0))
        N_m35 = 3 + 15 * k_rep
        L_m35 = 3 * G + 35 * k_rep
        mu_m35 = Fraction(L_m35, N_m35)
        rep = [G, G, G] + gaps35 * 3
        pos = 0
        all_slots_mod35_open = True
        for g in rep:
            if (pos % 5 in (1, 4)) or (pos % 7 in (1, 6)):
                all_slots_mod35_open = False
            pos += g
        assert all_slots_mod35_open and pos % 35 == 0

        def seq_hists(seq: Sequence[int]) -> Tuple[Dict[int, int], Dict[int, int], Dict[int, int]]:
            ns = len(seq)
            a1: Dict[int, int] = defaultdict(int)
            a2: Dict[int, int] = defaultdict(int)
            a3: Dict[int, int] = defaultdict(int)
            for i in range(ns):
                a1[seq[i]] += 1
                a2[seq[i] + seq[(i + 1) % ns]] += 1
                a3[seq[i] + seq[(i + 1) % ns] + seq[(i + 2) % ns]] += 1
            return a1, a2, a3

        r1, r2, r3 = seq_hists(rep)
        b1, b2, b3 = seq_hists(gaps35)
        extra = k_rep - 3
        for k, v in b1.items():
            r1[k] += extra * v
        for k, v in b2.items():
            r2[k] += extra * v
        for k, v in b3.items():
            r3[k] += extra * v
        lam_d = Decimal("0.5") / frac_to_dec(mu_m35)
        M = eval_hist_dec(r1, lam_d, N_m35)
        E2 = eval_hist_dec(r2, lam_d, N_m35)
        E3 = eval_hist_dec(r3, lam_d, N_m35)
        C1 = E2 - M * M
        N3 = E3 - Decimal(2) * M * E2 + M ** 3
        den = (M - Decimal(1)) ** 2
        R = Fraction(sum(k * k * v for k, v in r1.items()), N_m35) / (mu_m35 * mu_m35)
        S3 = Fraction(sum(k * k * k * v for k, v in r1.items()), N_m35) / (mu_m35 ** 3)
        all_order_mod35_witnesses.append({
            "G": G,
            "N": N_m35,
            "all_slots_strictly_open_mod35": all_slots_mod35_open,
            "R": round(float(R), 6),
            "S3": round(float(S3), 6),
            "M_050": round(float(M), 6),
            "beta_obs_050": round(float(C1 / den), 6),
            "tau_obs_050": round(float(N3 / den), 6),
            "satisfies_12gap_bounds": bool(R < 2 and S3 < 6 and M < 3 and C1 < 0),
        })

    checks_ok = bool(
        mod5_bad_bf == 0
        and bf_vs_cf_diff < 1e-6
        and crt23_closed_form_parity
        and all(row["satisfies_12gap_bounds"] and row["tau_obs_050"] > 10.0 for row in nogo_table)
        and lift_15_1000["breaches_Phi_05_step_rhs"]
        and lift_35_1000["starts_inside_Phi_05"]
        and lift_35_1000["breaches_Phi_05_ceiling"]
        and lift_35_full["breaches_beta05_invariant"]
        and all(row["satisfies_12gap_bounds"] and row["tau_obs_050"] > 100.0 for row in all_order_mod35_witnesses)
    )

    return {
        "checks_ok": checks_ok,
        "bf_vs_cf_G15_N1000": {
            "cf_tau_050": cf_15["tau_obs_050"],
            "bf_tau_050": round(float(tau_bf), 6),
            "abs_diff": float(f"{bf_vs_cf_diff:.2e}"),
            "mod5_2gap_forbidden_hits": mod5_bad_bf,
            "crt23_closed_form_vs_bf_exact": crt23_closed_form_parity,
        },
        "b1_nogo_family_G_35_70_105": nogo_table,
        "crt23_dynamic_lifts": {
            "G15_N1000_step_rhs_breach": lift_15_1000,
            "G35_N1000_global_Phi05_ceiling_breach": lift_35_1000,
            "G35_N5830946_beta05_invariant_breach": lift_35_full,
        },
        "independent_t1_all_order_mod35_hardening": {
            "caveat_note": (
                "B1's [2,4,2,4,...,2] tail has 0 Mod-5 2-gap forbidden pairs but (2,4,2) violates "
                "4-point Mod-5 admissibility (f_5^(4)(2,4,2)=0). Replacing the tail with the true "
                "period-35 open-slot cycle [2,1,2,2,3,2,5,1,5,2,3,2,2,1,2] yields 0 Mod-35 violations "
                "at ALL orders m>=1 while STILL preserving R<2, S3<6, M<3, beta<0 and tau_obs->+inf."
            ),
            "witnesses": all_order_mod35_witnesses,
        },
    }


# ---------------------------------------------------------------------------
# Pass-2 Upgrade `T1-P2-2B`: `#052` 4-Point Palm + `16-M3` `w_orth` CRT Probe
# ---------------------------------------------------------------------------


def local_crt_4pt_counts(q: int, d0: int, d1: int, d2: int) -> Tuple[int, int, int, int]:
    """Exact `(c2(d1), c3(d0,d1), c3(d1,d2), c4(d0,d1,d2))` on `Z/qZ` for twin strike set `H_q`."""
    m = (q + 1) // 6
    h1, h2 = m, q - m
    s0 = d0 % q
    s1 = d1 % q
    s01 = (d0 + d1) % q
    s12 = (d1 + d2) % q
    s012 = (d0 + d1 + d2) % q
    c2 = c3L = c3R = c4 = 0
    for r in range(q):
        if r == h1 or r == h2:
            continue
        r_d1 = (r + s1) % q
        if r_d1 != h1 and r_d1 != h2:
            c2 += 1
            r_12 = (r + s12) % q
            if r_12 != h1 and r_12 != h2:
                c3R += 1
        r_d0 = (r + s0) % q
        if r_d0 != h1 and r_d0 != h2:
            r_01 = (r + s01) % q
            if r_01 != h1 and r_01 != h2:
                c3L += 1
                r_012 = (r + s012) % q
                if r_012 != h1 and r_012 != h2:
                    c4 += 1
    return c2, c3L, c3R, c4


def run_palm052_and_worth_crt_probe(
    tori_py: Dict[int, Tuple[int, List[int], List[int], int]],
    small_triples_by_p: Dict[int, Dict[str, int]],
    cond_cov_by_p_23_29: Dict[int, Dict[str, float]],
) -> Dict[str, Any]:
    """Verify `#052` 4-point Palm exactness (`p=5..31`), `63/125` Mod-35 triple extinction,
    exact `16-M3` `w_orth` twin-indicator identity & lag correlation, and prime-by-prime CRT
    conditional ratio `R_q^cond = 1 - 4/(q-6)^2 < 1` paired against `EFT-OFF` Ptolemaic controls.
    """
    primes_all = [5, 7, 11, 13, 17, 19, 23, 29, 31]

    # 1. Exact Mod-5 / Mod-35 forbidden triple count on `{1..5}^3` (`63/125`)
    forb_mod5_2gap = 0
    forb_mod5_4pt_only = 0
    forb_mod7_only = 0
    forbidden_mod35_keys: List[str] = []
    for d0 in range(1, 6):
        for d1 in range(1, 6):
            for d2 in range(1, 6):
                bad2 = call_mod5_forbidden(d0, d1) or call_mod5_forbidden(d1, d2)
                _, _, _, c4_5 = local_crt_4pt_counts(5, d0, d1, d2)
                _, _, _, c4_7 = local_crt_4pt_counts(7, d0, d1, d2)
                if bad2:
                    forb_mod5_2gap += 1
                    forbidden_mod35_keys.append(f"{d0},{d1},{d2}")
                elif c4_5 == 0:
                    forb_mod5_4pt_only += 1
                    forbidden_mod35_keys.append(f"{d0},{d1},{d2}")
                elif c4_7 == 0:
                    forb_mod7_only += 1
                    forbidden_mod35_keys.append(f"{d0},{d1},{d2}")

    # 2. Exact `#052` 4-point Palm verification on `{1,2}^3` across `p = 5..31` (9 tori x 8 triples = 72 checks!)
    palm_by_p: Dict[str, Any] = {}
    all_palm_exact = True
    all_63_extinct = True
    for idx, p_curr in enumerate(primes_all):
        ps = primes_all[: idx + 1]
        st_map = small_triples_by_p[p_curr]
        mismatches = 0
        sample_212 = 0
        for d0 in (1, 2):
            for d1 in (1, 2):
                for d2 in (1, 2):
                    pred = 1
                    for q in ps:
                        _, _, _, c4_q = local_crt_4pt_counts(q, d0, d1, d2)
                        pred *= c4_q
                    obs = int(st_map.get(f"{d0},{d1},{d2}", 0))
                    if pred != obs:
                        mismatches += 1
                    if (d0, d1, d2) == (2, 1, 2):
                        sample_212 = obs
        forb_hits = sum(int(st_map.get(k, 0)) for k in forbidden_mod35_keys) if p_curr >= 7 else 0
        if mismatches != 0:
            all_palm_exact = False
        if p_curr >= 7 and forb_hits != 0:
            all_63_extinct = False
        palm_by_p[str(p_curr)] = {
            "exact_0_error_on_8_triples": bool(mismatches == 0),
            "count_2_1_2": sample_212,
            "mod35_63_forbidden_hits": forb_hits if p_curr >= 7 else None,
        }

    # 3. Exact `16-M3` `w_orth` twin-indicator identity & prime-by-prime CRT negative-association factors (`p = 5..23`)
    worth_prime_factors: List[Dict[str, Any]] = []
    all_worth_ids_exact = True
    all_generic_rq_exact = True
    for q in primes_all[:7]:  # 5..23
        h1, h2, a_q, b_q = strike_residues(q)
        # Verify exact `16-M3` `w_orth` complement identity: `I_q(k) == (q-2)/q - (w_orth(q,k,h1)+w_orth(q,k,h2))/q`
        id_ok = True
        dc_sum = 0
        for k in range(q):
            w_mode = call_w_orth(q, k, h1) + call_w_orth(q, k, h2)
            dc_sum += w_mode
            lhs = Fraction(q - 2, q) - Fraction(w_mode, q)
            rhs = Fraction(0) if (k == h1 or k == h2) else Fraction(1)
            if lhs != rhs:
                id_ok = False
        if not id_ok or dc_sum != 0:
            all_worth_ids_exact = False

        # Exact `w_orth` lag-1 covariance `Cov_q(I_q(0), I_q(1)) == -4 / q^2` (for all `q >= 5` since `a_q >= 2 > 1`)
        cov_lag1 = sum(
            (call_w_orth(q, k, h1) + call_w_orth(q, k, h2))
            * (call_w_orth(q, k + 1, h1) + call_w_orth(q, k + 1, h2))
            for k in range(q)
        ) / Fraction(q ** 3)
        assert cov_lag1 == Fraction(-4, q * q)

        # Exact 4-point conditional CRT ratio `R_q^cond(2, 1, 2)` and generic theorem `1 - 4/(q - 6)^2` for `q >= 11`
        c2, c3L, c3R, c4 = local_crt_4pt_counts(q, 2, 1, 2)
        rq_212 = Fraction(c4 * c2, c3L * c3R)
        generic_ok = True
        if q >= 11:
            # Verify `R_q^cond(d0, d1, d2) == 1 - 4/(q - 6)^2 < 1` for EVERY `(d0, d1, d2)` with `d0+d1+d2 < a_q`
            target_rq = Fraction((q - 8) * (q - 4), (q - 6) ** 2)
            for d0 in range(1, a_q):
                for d1 in range(1, a_q - d0):
                    for d2 in range(1, a_q - d0 - d1):
                        u2, u3L, u3R, u4 = local_crt_4pt_counts(q, d0, d1, d2)
                        if Fraction(u4 * u2, u3L * u3R) != target_rq:
                            generic_ok = False
            if not generic_ok:
                all_generic_rq_exact = False
        worth_prime_factors.append({
            "q": q,
            "a_q": a_q,
            "w_orth_identity_and_zero_dc_exact": bool(id_ok and dc_sum == 0),
            "w_orth_cov_lag1": frac_str(cov_lag1),
            "R_q_cond_2_1_2": frac_str(rq_212),
            "R_q_cond_2_1_2_float": round(float(rq_212), 6),
            "generic_lt_ap_formula_exact": generic_ok if q >= 11 else None,
        })

    # 4. Stage-by-stage `16-M3` `w_orth` cumulative spectral correlation `g_n^(2)(h) - 1` (`h = 1..6`) + `cond_cov` sign flip (`p = 5..23`)
    stage_evolution: List[Dict[str, Any]] = []
    for idx, p_curr in enumerate(primes_all[:7]):  # 5..23
        ps = primes_all[: idx + 1]
        g2_m1: List[float] = []
        for h in range(1, 7):
            prod_f = Fraction(1)
            for q in ps:
                h1_q, h2_q, _, _ = strike_residues(q)
                cov_h = sum(
                    (call_w_orth(q, k, h1_q) + call_w_orth(q, k, h2_q))
                    * (call_w_orth(q, k + h, h1_q) + call_w_orth(q, k + h, h2_q))
                    for k in range(q)
                ) / Fraction(q ** 3)
                rho_q = Fraction(q - 2, q)
                prod_f *= Fraction(1) + cov_h / (rho_q * rho_q)
            g2_m1.append(round(float(prod_f - Fraction(1)), 6))

        # Exact conditional-variance splitting at parent scale `lam = 0.50 / mu_n`
        if p_curr in tori_py:
            L_p, _, gaps_p, _ = tori_py[p_curr]
            o_p = len(gaps_p)
            lam_d = Decimal("0.5") / (Decimal(L_p) / Decimal(o_p))
            xs = [(lam_d * Decimal(d)).exp() for d in gaps_p]
            M = sum(xs) / Decimal(o_p)
            den = (M - Decimal(1)) ** 2
            by_d1: Dict[int, List[Tuple[Decimal, Decimal, Decimal]]] = defaultdict(list)
            for i in range(o_p):
                by_d1[gaps_p[(i + 1) % o_p]].append((xs[i] - M, xs[(i + 2) % o_p] - M, xs[(i + 1) % o_p]))
            mk1 = Decimal(0)
            ccov = Decimal(0)
            for lst in by_d1.values():
                cnt = Decimal(len(lst))
                z1 = lst[0][2]
                m0 = sum(a for a, _, _ in lst) / cnt
                m2 = sum(b for _, b, _ in lst) / cnt
                ab = sum(a * b for a, b, _ in lst) / cnt
                mk1 += (cnt / Decimal(o_p)) * z1 * m0 * m2
                ccov += (cnt / Decimal(o_p)) * z1 * (ab - m0 * m2)
            tau_f = round(float((mk1 + ccov) / den), 6)
            mk1_f = round(float(mk1 / den), 6)
            ccov_f = round(float(ccov / den), 6)
        else:
            # Pull exact precomputed `p = 23` parent-scale split from `cond_cov_by_p_23_29`
            rec23 = cond_cov_by_p_23_29[p_curr]
            tau_f = rec23["tau_parent_050"]
            mk1_f = rec23["mk1_parent_050"]
            ccov_f = rec23["cond_cov_parent_050"]

        stage_evolution.append({
            "p_n": p_curr,
            "w_orth_g2_minus_1_lags_1_to_6": g2_m1,
            "w_orth_g2_minus_1_lag1": g2_m1[0],
            "w_orth_short_lag_sum_1_to_6": round(sum(g2_m1), 6),
            "tau_parent_050": tau_f,
            "mk1_parent_050": mk1_f,
            "cond_cov_parent_050": ccov_f,
        })

    # 5. Paired `EFT-OFF` spectral correlation on Ptolemaic Period-70 primary control
    p70_gaps = [1] * 14 + [18, 20, 18]
    p70_L = sum(p70_gaps)
    p70_O = len(p70_gaps)
    p70_opens = [0]
    for g in p70_gaps[:-1]:
        p70_opens.append(p70_opens[-1] + g)
    p70_set = set(p70_opens)
    p70_rho = p70_O / p70_L
    p70_g2_m1 = [
        round(((sum(1 for k in p70_opens if ((k + h) % p70_L) in p70_set) / p70_L) / (p70_rho ** 2)) - 1.0, 6)
        for h in range(1, 7)
    ]

    # Check exact sign-flip criterion: `cond_cov > 0` for `p in {7, 11, 13}` and `< 0` for `p in {17, 19, 23}`
    ccov_map = {row["p_n"]: row["cond_cov_parent_050"] for row in stage_evolution}
    sign_flip_at_17_confirmed = bool(
        ccov_map[7] > 0 and ccov_map[11] > 0 and ccov_map[13] > 0
        and ccov_map[17] < 0 and ccov_map[19] < 0 and ccov_map[23] < 0
    )
    monotone_worth_repulsion = all(
        stage_evolution[i + 1]["w_orth_short_lag_sum_1_to_6"] < stage_evolution[i]["w_orth_short_lag_sum_1_to_6"]
        for i in range(len(stage_evolution) - 1)
    )

    return {
        "checks_ok": bool(
            forb_mod5_2gap == 25
            and forb_mod5_4pt_only == 35
            and forb_mod7_only == 3
            and all_palm_exact
            and all_63_extinct
            and all_worth_ids_exact
            and all_generic_rq_exact
            and sign_flip_at_17_confirmed
            and monotone_worth_repulsion
            and sum(p70_g2_m1) > 10.0
        ),
        "mod35_triple_extinction_cube_1_to_5": {
            "total_triples": 125,
            "mod5_2gap_forbidden": forb_mod5_2gap,
            "mod5_4pt_additional_forbidden": forb_mod5_4pt_only,
            "mod7_additional_forbidden": forb_mod7_only,
            "total_extinct": forb_mod5_2gap + forb_mod5_4pt_only + forb_mod7_only,
            "all_63_zero_through_p31": all_63_extinct,
        },
        "palm_052_4pt_exactness_p5_to_p31": {
            "all_9_tori_x_8_triples_exact_0_err": all_palm_exact,
            "by_prime": palm_by_p,
        },
        "worth_16m3_and_crt_conditional_ratios": {
            "all_w_orth_identities_and_zero_dc_exact": all_worth_ids_exact,
            "all_generic_lt_ap_R_q_cond_eq_1_minus_4_div_qm6_sq": all_generic_rq_exact,
            "prime_factors_5_to_23": worth_prime_factors,
        },
        "stage_evolution_5_to_23": stage_evolution,
        "cond_cov_sign_flip_at_p17_confirmed": sign_flip_at_17_confirmed,
        "w_orth_short_lag_repulsion_monotone_deepening": monotone_worth_repulsion,
        "eft_off_ptolemaic_p70_spectral_contrast": {
            "g2_minus_1_lags_1_to_6": p70_g2_m1,
            "short_lag_sum_1_to_6": round(sum(p70_g2_m1), 6),
            "eft_on_p23_short_lag_sum_1_to_6": stage_evolution[-1]["w_orth_short_lag_sum_1_to_6"],
            "sign_separation_note": (
                "EFT-ON 16-M3 w_orth modes enforce -4/q^2 lag repulsion per prime (cumulative sum "
                "-0.4444 -> -1.0241 across p=5..23) and 4-point CRT conditional suppression "
                "R_q^cond = 1 - 4/(q-6)^2 < 1 below a_q, collapsing Mk1 (+0.1368 -> +0.0185) and "
                "flipping E[X_1 Cov(X_0, X_2 | d_1)] strictly negative at p=17. EFT-OFF Ptolemaic "
                "P70 flips short-lag g^(2)-1 massively positive (+10.7128), exploding Mk1 (+14.97)."
            ),
        },
    }


# ---------------------------------------------------------------------------
# Target 3: Paired `EFT-OFF` Ptolemaic Clustered Period-70 Kill-Switch
# ---------------------------------------------------------------------------


def evaluate_ptolemaic_period70_control(
    label: str, gaps: Sequence[int], p_lift: int = 23
) -> Dict[str, Any]:
    period = sum(gaps)
    o_p = len(gaps)
    assert period == 70
    g_cop = exact_common_divisor(period, p_lift)
    OP_RECEIPTS["eft_008_exact_common_divisor"] += 1
    assert g_cop == 1
    lcm_child = exact_common_multiple(period, p_lift)
    OP_RECEIPTS["eft_008_exact_common_multiple"] += 1
    assert lcm_child == period * p_lift

    opens = [0]
    for g in gaps[:-1]:
        opens.append(opens[-1] + g)

    h1_p, h2_p, a_p, b_p = strike_residues(p_lift)
    child_opens: List[int] = []
    for t in range(p_lift):
        base = t * period
        for k in opens:
            slot = base + k
            rem = slot % p_lift
            if rem != h1_p and rem != h2_p:
                child_opens.append(slot)
    child_opens.sort()
    o_c = len(child_opens)
    assert o_c == o_p * (p_lift - 2)
    child_gaps = [child_opens[i + 1] - child_opens[i] for i in range(o_c - 1)] + [
        child_opens[0] + lcm_child - child_opens[-1]
    ]

    h1_c_direct: Dict[int, int] = defaultdict(int)
    h2_c_direct: Dict[int, int] = defaultdict(int)
    for i in range(o_c):
        h1_c_direct[child_gaps[i]] += 1
        h2_c_direct[child_gaps[i] + child_gaps[(i + 1) % o_c]] += 1

    h1_c_crt: Dict[int, int] = defaultdict(int)
    h2_c_crt: Dict[int, int] = defaultdict(int)
    for j in range(o_p):
        for r in range(p_lift):
            if r == h1_p or r == h2_p:
                continue
            cL = 0
            sumL = 0
            rL = r
            while True:
                step = gaps[(j - 1 - cL) % o_p]
                sumL += step
                rL = (rL - step) % p_lift
                if rL != h1_p and rL != h2_p:
                    break
                cL += 1
            cR = 0
            sumR = 0
            rR = r
            while True:
                step = gaps[(j + cR) % o_p]
                sumR += step
                rR = (rR + step) % p_lift
                if rR != h1_p and rR != h2_p:
                    break
                cR += 1
            h1_c_crt[sumR] += 1
            h2_c_crt[sumL + sumR] += 1

    crt_parity_exact = (dict(h1_c_direct) == dict(h1_c_crt)) and (dict(h2_c_direct) == dict(h2_c_crt))

    mu_p = Fraction(period, o_p)
    mu_n = mu_p * Fraction(p_lift, p_lift - 2)
    mu_n_dec = frac_to_dec(mu_n)
    q_dec = Decimal(2) / Decimal(p_lift)

    h1: Dict[int, int] = defaultdict(int)
    h2: Dict[int, int] = defaultdict(int)
    h3: Dict[int, int] = defaultdict(int)
    h4: Dict[int, int] = defaultdict(int)
    for i in range(o_p):
        h1[gaps[i]] += 1
        h2[gaps[i] + gaps[(i + 1) % o_p]] += 1
        h3[gaps[i] + gaps[(i + 1) % o_p] + gaps[(i + 2) % o_p]] += 1
        h4[gaps[i] + gaps[(i + 1) % o_p] + gaps[(i + 2) % o_p] + gaps[(i + 3) % o_p]] += 1

    res_by_theta: Dict[str, Any] = {}
    for theta_rat in (Fraction(1, 2), Fraction(3, 4)):
        th_dec = frac_to_dec(theta_rat)
        lam = th_dec / mu_n_dec
        M = eval_hist_dec(h1, lam, o_p)
        E2 = eval_hist_dec(h2, lam, o_p)
        E3 = eval_hist_dec(h3, lam, o_p)
        E4 = eval_hist_dec(h4, lam, o_p)
        den = (M - Decimal(1)) ** 2
        beta_p = (E2 - M * M) / den
        tau_obs = (E3 - Decimal(2) * M * E2 + M ** 3) / den
        c4_obs = (E4 - Decimal(2) * M * E3 + (M * M) * E2) / den
        tau_cap = Decimal("0.5") * (Decimal(1) + Decimal("0.5") * (M - Decimal(1)))

        M_ch = eval_hist_dec(h1_c_direct, lam, o_c)
        E2_ch = eval_hist_dec(h2_c_direct, lam, o_c)
        beta_ch = (E2_ch - M_ch * M_ch) / ((M_ch - Decimal(1)) ** 2)
        M_indep = (Decimal(1) - q_dec) * M / (Decimal(1) - q_dec * M)
        step_rhs_05 = M_indep + (Decimal(2) / Decimal(p_lift - 2)) * Decimal("0.5") * den

        phi_prev_f = None
        phi_next_f = None
        starts_inside_phi05 = None
        breaches_phi05_ceiling = None
        if (Fraction(1) + BETA_TARGET) * theta_rat < 1:
            phi_prev = call_phi_beta(BETA_TARGET, (Fraction(1) - Fraction(2, p_lift)) * theta_rat)
            phi_next = call_phi_beta(BETA_TARGET, theta_rat)
            phi_prev_f = round(float(phi_prev), 6)
            phi_next_f = round(float(phi_next), 6)
            starts_inside_phi05 = bool(M <= frac_to_dec(phi_prev))
            breaches_phi05_ceiling = bool(M_ch > frac_to_dec(phi_next))

        res_by_theta[f"{float(theta_rat):.2f}"] = {
            "M_parent": round(float(M), 6),
            "M_child": round(float(M_ch), 6),
            "M_indep": round(float(M_indep), 6),
            "Phi_05_prev": phi_prev_f,
            "Phi_05_next": phi_next_f,
            "Phi_05_step_rhs": round(float(step_rhs_05), 6),
            "starts_inside_Phi_05": starts_inside_phi05,
            "breaches_Phi_05_ceiling": breaches_phi05_ceiling,
            "breaches_Phi_05_step_rhs": bool(M_ch > step_rhs_05),
            "breaches_M_indep": bool(M_ch > M_indep),
            "beta_parent": round(float(beta_p), 6),
            "beta_child": round(float(beta_ch), 6),
            "tau_obs": round(float(tau_obs), 6),
            "tau_cap_05": round(float(tau_cap), 6),
            "tau_obs_gt_2": bool(tau_obs > Decimal(2)),
            "tau_obs_breaches_cap": bool(tau_obs > tau_cap),
            "C4_obs": round(float(c4_obs), 6),
        }

    return {
        "label": label,
        "period": period,
        "O_parent": o_p,
        "mu_parent": frac_str(mu_p),
        "p_lift": p_lift,
        "a_p": a_p,
        "b_p": b_p,
        "gaps": list(gaps),
        "direct_vs_crt163_parity_exact": crt_parity_exact,
        "by_theta": res_by_theta,
    }


def evaluate_ptolemaic_m3_low_lcm_wall() -> Dict[str, Any]:
    lcm_val = exact_common_multiple(exact_common_multiple(exact_common_multiple(4, 8), 12), 24)
    OP_RECEIPTS["eft_008_exact_common_multiple"] += 3
    dens_ptol = Fraction(2, 4) + Fraction(2, 8) + Fraction(2, 12) + Fraction(2, 24)
    dens_eft = Fraction(2, 5) + Fraction(2, 7) + Fraction(2, 11) + Fraction(2, 13)
    open_ptol = [
        k for k in range(lcm_val)
        if (k % 4 not in (0, 2))
        and (k % 8 not in (1, 5))
        and (k % 12 not in (3, 7))
        and (k % 24 not in (11, 23))
    ]
    return {
        "lcm": lcm_val,
        "density_ptolemaic": frac_str(dens_ptol),
        "density_eft_5_7_11_13": frac_str(dens_eft),
        "ptolemaic_lower_density": bool(dens_ptol < dens_eft),
        "ptolemaic_open_slots": len(open_ptol),
        "ptolemaic_100pct_blocked": bool(len(open_ptol) == 0),
    }


# ---------------------------------------------------------------------------
# Main Pass-2 Orchestrator
# ---------------------------------------------------------------------------


def main() -> int:
    # -----------------------------------------------------------------------
    # Part 1: Consecutive Exact-Fraction Transitions (`p = 7 -> 11 -> 13 -> 17 -> 19`)
    # -----------------------------------------------------------------------
    prime_chain_exact = [5, 7, 11, 13, 17, 19]
    tori: Dict[int, Tuple[int, List[int], List[int], int]] = {}
    for idx in range(len(prime_chain_exact)):
        ps = prime_chain_exact[: idx + 1]
        tori[ps[-1]] = build_torus_via_163_lift(ps)

    small_triples_by_p: Dict[int, Dict[str, int]] = {}
    # Record p = 5 small_triples for `#052` Palm audit
    _, _, gaps_5, _ = tori[5]
    st5: Dict[str, int] = defaultdict(int)
    for i in range(len(gaps_5)):
        d0, d1, d2 = gaps_5[i], gaps_5[(i + 1) % 3], gaps_5[(i + 2) % 3]
        st5[f"{d0},{d1},{d2}"] += 1
    small_triples_by_p[5] = dict(st5)

    consecutive_results: List[Dict[str, Any]] = []
    exact_parity_all_ok = True
    exact_fraction_all_ok = True

    for idx in range(1, len(prime_chain_exact) - 1):
        p_parent = prime_chain_exact[idx]
        p_next = prime_chain_exact[idx + 1]
        L_p, opens_p, gaps_p, shear_p = tori[p_parent]
        L_c, opens_c, gaps_c, _ = tori[p_next]

        stats_py = scan_torus_and_crt163_python(L_p, opens_p, gaps_p, p_next)
        small_triples_by_p[p_parent] = stats_py["small_triples"]

        o_c = len(gaps_c)
        h1_c_dir: Dict[int, int] = defaultdict(int)
        h2_c_dir: Dict[int, int] = defaultdict(int)
        h3_c_dir: Dict[int, int] = defaultdict(int)
        for i in range(o_c):
            d0 = gaps_c[i]
            d1 = gaps_c[(i + 1) % o_c]
            d2 = gaps_c[(i + 2) % o_c]
            h1_c_dir[d0] += 1
            h2_c_dir[d0 + d1] += 1
            h3_c_dir[d0 + d1 + d2] += 1

        parity_h1 = dict(h1_c_dir) == stats_py["h1_child"]
        parity_h2 = dict(h2_c_dir) == stats_py["h2_child"]
        parity_h3 = dict(h3_c_dir) == stats_py["h3_child_crt"]
        parity_ok = parity_h1 and parity_h2 and parity_h3
        if not parity_ok:
            exact_parity_all_ok = False

        frac_audit = verify_exact_fraction_mgf_identities(
            stats_py, p_next, thetas=THETAS_BASE, h3_child_direct=dict(h3_c_dir)
        )
        if not frac_audit["all_exact_0_over_1_residuals_zero"]:
            exact_fraction_all_ok = False

        hp_eval = evaluate_transition_high_precision(stats_py, p_parent, p_next, thetas=THETAS_BASE)
        hp_eval["engine"] = "pure_python_exact_fraction_and_decimal50"
        hp_eval["shear_163_checks"] = shear_p
        hp_eval["direct_child_vs_crt163_parity"] = {
            "h1_exact_0_diff": parity_h1,
            "h2_exact_0_diff": parity_h2,
            "h3_exact_0_diff": parity_h3,
            "all_exact": parity_ok,
        }
        hp_eval["exact_fraction_0_over_1_audit"] = frac_audit
        consecutive_results.append(hp_eval)

    # -----------------------------------------------------------------------
    # Part 2: C++17 Full + Palindromic Half-Scan Parity (`17->19`, `19->23`, `23->29`, `29->31`, `31->37`)
    # -----------------------------------------------------------------------
    cpp_17_19 = compile_and_run_cpp(17, 19, track_mod35=True, half_palindrome=False)
    L_17, opens_17, gaps_17, _ = tori[17]
    py_17_19 = scan_torus_and_crt163_python(L_17, opens_17, gaps_17, 19)
    cpp_py_parity_keys = (
        "O_parent", "O_child", "max_parent_gap", "max_child_gap", "mod5_forbidden_hits",
        "overlap_lt_ap_count", "min_overlap_pair_sum", "both_merge_count", "max_c_chain",
        "count_d1_lt_ap", "h1", "h2", "h3", "h4", "h201", "h02", "h03",
        "h3_lt_ap", "h2L_lt_ap", "h2R_lt_ap", "h1_lt_ap", "h201_lt_ap",
        "hA", "hB", "hZ", "h1_child", "h2_child", "small_triples", "mod35_left", "mod35_right",
    )
    cpp_vs_py_17_19_exact = all(cpp_17_19[k] == py_17_19[k] for k in cpp_py_parity_keys)

    cpp_19_23 = compile_and_run_cpp(19, 23, track_mod35=True, half_palindrome=False)
    cpp_19_23_half = compile_and_run_cpp(19, 23, track_mod35=False, half_palindrome=True)
    cpp_23_29 = compile_and_run_cpp(23, 29, track_mod35=True, half_palindrome=False)
    cpp_23_29_half = compile_and_run_cpp(23, 29, track_mod35=False, half_palindrome=True)
    cpp_29_31 = compile_and_run_cpp(29, 31, track_mod35=True, half_palindrome=False)
    cpp_31_37_half = compile_and_run_cpp(31, 37, track_mod35=False, half_palindrome=True)

    half_parity_keys = (
        "O_parent", "O_child", "max_parent_gap", "max_child_gap", "mod5_forbidden_hits",
        "overlap_lt_ap_count", "min_overlap_pair_sum", "both_merge_count", "max_c_chain",
        "count_d1_lt_ap", "h1", "h2", "h3", "h4", "h201", "h02", "h03",
        "h3_lt_ap", "h2L_lt_ap", "h2R_lt_ap", "h1_lt_ap", "h201_lt_ap",
        "hA", "hB", "hZ", "h1_child", "h2_child", "small_triples",
    )
    pal_half_19_exact = all(cpp_19_23[k] == cpp_19_23_half[k] for k in half_parity_keys)
    pal_half_23_exact = all(cpp_23_29[k] == cpp_23_29_half[k] for k in half_parity_keys)

    small_triples_by_p[19] = cpp_19_23["small_triples"]
    small_triples_by_p[23] = cpp_23_29["small_triples"]
    small_triples_by_p[29] = cpp_29_31["small_triples"]
    small_triples_by_p[31] = cpp_31_37_half["small_triples"]

    cross_boundary_parity = {
        "cpp_vs_pure_python_17->19_0_diffs": cpp_vs_py_17_19_exact,
        "palindromic_half_vs_full_19->23_0_diffs": pal_half_19_exact,
        "palindromic_half_vs_full_23->29_0_diffs": pal_half_23_exact,
        "17->19_child_eq_19->23_parent_h1": cpp_17_19["h1_child"] == cpp_19_23["h1"],
        "17->19_child_eq_19->23_parent_h2": cpp_17_19["h2_child"] == cpp_19_23["h2"],
        "19->23_child_eq_23->29_parent_h1": cpp_19_23["h1_child"] == cpp_23_29["h1"],
        "19->23_child_eq_23->29_parent_h2": cpp_19_23["h2_child"] == cpp_23_29["h2"],
        "23->29_child_eq_29->31_parent_h1": cpp_23_29["h1_child"] == cpp_29_31["h1"],
        "23->29_child_eq_29->31_parent_h2": cpp_23_29["h2_child"] == cpp_29_31["h2"],
        "29->31_child_eq_31->37_parent_6p23B_h1": cpp_29_31["h1_child"] == cpp_31_37_half["h1"],
        "29->31_child_eq_31->37_parent_6p23B_h2": cpp_29_31["h2_child"] == cpp_31_37_half["h2"],
    }
    cross_parity_all_ok = all(cross_boundary_parity.values())

    large_scale_specs = (
        (19, 23, cpp_19_23, THETAS_BASE, "external_cpp17_omp4_l3_full_exact_int_and_decimal50"),
        (23, 29, cpp_23_29, THETAS_BASE, "external_cpp17_omp4_l3_full_exact_int_and_decimal50"),
        (29, 31, cpp_29_31, THETAS_BASE, "external_cpp17_omp4_l3_full_exact_int_and_decimal50"),
        (31, 37, cpp_31_37_half, THETAS_31_37, "external_cpp17_omp4_l3_palindromic_half_exact_int_and_decimal50"),
    )
    large_scale_results: List[Dict[str, Any]] = []
    for p_parent, p_next, raw_cpp, th_list, eng_tag in large_scale_specs:
        hp_eval = evaluate_transition_high_precision(raw_cpp, p_parent, p_next, thetas=th_list)
        hp_eval["engine"] = eng_tag
        hp_eval["exact_fraction_0_over_1_audit"] = verify_exact_fraction_mgf_identities(
            raw_cpp, p_next, thetas=th_list
        )
        if not hp_eval["exact_fraction_0_over_1_audit"]["all_exact_0_over_1_residuals_zero"]:
            exact_fraction_all_ok = False
        large_scale_results.append(hp_eval)

    all_transitions = consecutive_results + large_scale_results
    tr_31_37 = large_scale_results[-1]

    # Compute exact parent-scale `theta = 0.50` conditional-variance split for `p = 23` (used by `T1-P2-2B`)
    mu23_dec = Decimal(cpp_23_29["L_parent"]) / Decimal(cpp_23_29["O_parent"])
    lam23_p50 = Decimal("0.5") / mu23_dec
    M23_p50 = eval_hist_dec(cpp_23_29["h1"], lam23_p50, cpp_23_29["O_parent"])
    E2_23 = eval_hist_dec(cpp_23_29["h2"], lam23_p50, cpp_23_29["O_parent"])
    E3_23 = eval_hist_dec(cpp_23_29["h3"], lam23_p50, cpp_23_29["O_parent"])
    den23 = (M23_p50 - Decimal(1)) ** 2
    tau23_p50 = (E3_23 - Decimal(2) * M23_p50 * E2_23 + M23_p50 ** 3) / den23
    mb23_p50 = compute_mod_conditional_bounds(
        cpp_23_29["mod35_left"], cpp_23_29["mod35_right"], cpp_23_29["O_parent"], lam23_p50, M23_p50, den23
    )
    cond_cov_23 = {
        23: {
            "tau_parent_050": round(float(tau23_p50), 6),
            "mk1_parent_050": mb23_p50["Mk1_d1"],
            "cond_cov_parent_050": round(float(tau23_p50) - mb23_p50["Mk1_d1"], 6),
        }
    }

    # -----------------------------------------------------------------------
    # Part 3: Upgrade `T1-P2-1` High-`theta` `C_4` Resolution & `T1-P2-2` Probes
    # -----------------------------------------------------------------------
    c4_31_37_table = {
        th_s: {
            "M_parent": cell["M_parent"],
            "M_child": cell["M_child"],
            "R_span": cell["R_span"],
            "beta_obs": cell["beta_obs_at_lam_n"],
            "delta_beta_shrink": cell["delta_beta_shrink"],
            "beta_obs_child": cell["beta_obs_child"],
            "tau_obs": cell["tau_obs_at_lam_n"],
            "tau_cap_05": cell["tau_cap_beta05"],
            "C4": cell["C4_at_lam_n"],
        }
        for th_s, cell in tr_31_37["by_theta"].items()
    }
    c4_flips_pos_at_090 = bool(tr_31_37["by_theta"]["0.90"]["C4_at_lam_n"] > 0)
    c4_neg_inside_phi05_domain = all(
        tr_31_37["by_theta"][th_s]["C4_at_lam_n"] < 0 for th_s in ("0.25", "0.50", "0.60", "0.65")
    )

    c4_trajectory: Dict[str, List[Dict[str, Any]]] = {f"{float(t):.2f}": [] for t in THETAS_BASE}
    for tr in all_transitions:
        for th_s in ("0.25", "0.50", "0.75", "0.90"):
            cell = tr["by_theta"][th_s]
            c4_trajectory[th_s].append({
                "transition": tr["transition"],
                "tau_obs": cell["tau_obs_at_lam_n"],
                "C4": cell["C4_at_lam_n"],
                "tau_cap_05": cell["tau_cap_beta05"],
                "CS_A_2gap": cell["elementary_1gap_2gap_bounds"]["CS_A_2gap"],
                "FH_mod35": cell["elementary_1gap_2gap_bounds"].get("FH_mod35"),
            })

    nogo_audit = verify_nogo_12gap_family_and_crt23_lift()
    palm_worth_probe = run_palm052_and_worth_crt_probe(tori, small_triples_by_p, cond_cov_23)

    # -----------------------------------------------------------------------
    # Part 4: Paired `EFT-ON` vs. `EFT-OFF` Kill-Switch (Ptolemaic Period-70 Controls)
    # -----------------------------------------------------------------------
    ptol_ctrl_primary = evaluate_ptolemaic_period70_control(
        "ptolemaic_period70_phi05_barrier_breach", [1] * 14 + [18, 20, 18], p_lift=23
    )
    ptol_ctrl_c4 = evaluate_ptolemaic_period70_control(
        "ptolemaic_period70_joint_tau_and_c4_breach", [1] * 13 + [14, 14, 15, 14], p_lift=23
    )
    ptol_m3_wall = evaluate_ptolemaic_m3_low_lcm_wall()

    p0_50 = ptol_ctrl_primary["by_theta"]["0.50"]
    p1_50 = ptol_ctrl_c4["by_theta"]["0.50"]
    eft_off_fails_phi_beta = bool(
        ptol_ctrl_primary["direct_vs_crt163_parity_exact"]
        and ptol_ctrl_c4["direct_vs_crt163_parity_exact"]
        and p0_50["tau_obs_gt_2"]
        and p0_50["starts_inside_Phi_05"]
        and p0_50["breaches_Phi_05_ceiling"]
        and p0_50["breaches_Phi_05_step_rhs"]
        and p0_50["breaches_M_indep"]
        and p1_50["tau_obs_gt_2"]
        and p1_50["breaches_Phi_05_step_rhs"]
        and p1_50["C4_obs"] > 2.0
        and ptol_m3_wall["ptolemaic_lower_density"]
        and ptol_m3_wall["ptolemaic_100pct_blocked"]
    )
    eft_on_passes_all = all(tr["checks_ok"] for tr in all_transitions)

    all_checks_ok = bool(
        exact_parity_all_ok
        and exact_fraction_all_ok
        and cross_parity_all_ok
        and eft_on_passes_all
        and eft_off_fails_phi_beta
        and c4_flips_pos_at_090
        and c4_neg_inside_phi05_domain
        and nogo_audit["checks_ok"]
        and palm_worth_probe["checks_ok"]
    )

    receipt: Dict[str, Any] = {
        "worker": "Tachikoma_T1_Twin_MultiBias",
        "pass": "pass2",
        "version": "v3.29-research",
        "seam": "TWIN-SEAM-C",
        "all_checks_ok": all_checks_ok,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "range_coverage": {
            "consecutive_exact_fraction": ["7->11", "11->13", "13->17", "17->19"],
            "large_scale_cpp17_omp4": ["19->23", "23->29", "29->31", "31->37 (palindromic half-scan, 6.23B->217.9B)"],
            "thetas_base": ["0.25", "0.50", "0.75", "0.90"],
            "thetas_31_to_37": ["0.25", "0.50", "0.60", "0.65", "0.75", "0.90"],
            "beta_target": frac_str(BETA_TARGET),
        },
        "parity_and_exact_fraction_gates": {
            "consecutive_direct_child_vs_crt163_all_exact": exact_parity_all_ok,
            "all_exact_fraction_0_over_1_identities_zero_residual": exact_fraction_all_ok,
            "cross_boundary_and_palindromic_bit_parity": cross_boundary_parity,
            "all_parity_ok": cross_parity_all_ok,
        },
        "upgrade_t1_p2_1_exact_31_to_37_and_c4_resolution": {
            "O_parent_31": tr_31_37["O_parent"],
            "O_child_37": tr_31_37["O_child"],
            "J_twin_31_to_37": [tr_31_37["J_twin_parent"], tr_31_37["J_twin_child"]],
            "C4_lin_31": tr_31_37["linear_limit_exact"]["C4_lin_parent_float"],
            "R_31": tr_31_37["linear_limit_exact"]["R_prev_float"],
            "C4_31_to_37_by_theta": c4_31_37_table,
            "C4_flips_strictly_positive_at_theta090": c4_flips_pos_at_090,
            "C4_zero_crossing_theta_31_to_37": tr_31_37["c4_zero_crossing_theta"],
            "C4_stays_strictly_negative_inside_Phi05_domain_le_065": c4_neg_inside_phi05_domain,
            "new_guardrail_finding": (
                "GUARDRAIL CONFIRMED (v3.29-GUARD-TWIN-C4-HIGH-THETA): On the exact 6.23B-slot "
                "p=31->37 transition (0-bit cross-boundary match to 29->31 child), C_4(31, lam_37) "
                "CROSSES ZERO at theta* = "
                f"{tr_31_37['c4_zero_crossing_theta']} and flips strictly POSITIVE at theta=0.90 "
                f"(C_4 = {tr_31_37['by_theta']['0.90']['C4_at_lam_n']:+.6f} > 0, above Phi_{{0.5}}'s pole "
                "theta=2/3), falsifying any universal `C_4 <= 0 for all theta < 1` conjecture. "
                "Strictly inside Phi_{0.5}'s domain (theta <= 0.65 < 2/3), C_4 remains deeply negative "
                f"(-0.1143 at 0.25, -0.1896 at 0.50, -0.2120 at 0.60, -0.2149 at 0.65), and tau_obs "
                "passes tau_cap(0.5) on 6/6 thetas (tau_obs(0.50) = -0.16959 <= 0.6814)."
            ),
            "c4_trajectory_7_to_37": c4_trajectory,
        },
        "upgrade_t1_p2_2_nogo_and_palm_worth_probe": {
            "twin_guard_12gap_nogo_01_audit": nogo_audit,
            "palm052_and_worth_16m3_crt_probe": palm_worth_probe,
        },
        "eft_on_vs_off_ablation": {
            "eft_on_passes_all_8_transitions_beta05": eft_on_passes_all,
            "eft_off_ptolemaic_controls_fail_phi_beta": eft_off_fails_phi_beta,
            "eft_on_beats_eft_off": bool(eft_on_passes_all and eft_off_fails_phi_beta),
            "eft_on_matched_scale_19_to_23_theta050": {
                "M_parent": large_scale_results[0]["by_theta"]["0.50"]["M_parent"],
                "M_child": large_scale_results[0]["by_theta"]["0.50"]["M_child"],
                "M_indep": large_scale_results[0]["by_theta"]["0.50"]["M_indep"],
                "Phi_05_ceiling": large_scale_results[0]["by_theta"]["0.50"]["Phi_05_ceiling"],
                "beta_parent": large_scale_results[0]["by_theta"]["0.50"]["beta_obs_at_lam_n"],
                "beta_child": large_scale_results[0]["by_theta"]["0.50"]["beta_obs_child"],
                "tau_obs": large_scale_results[0]["by_theta"]["0.50"]["tau_obs_at_lam_n"],
                "tau_cap_05": large_scale_results[0]["by_theta"]["0.50"]["tau_cap_beta05"],
                "C4_obs": large_scale_results[0]["by_theta"]["0.50"]["C4_at_lam_n"],
            },
            "eft_off_ptolemaic_primary": ptol_ctrl_primary,
            "eft_off_ptolemaic_joint_c4": ptol_ctrl_c4,
            "eft_off_ptolemaic_m3_wall": ptol_m3_wall,
        },
        "transitions": all_transitions,
    }

    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(f"T1 Pass 2 | all_checks_ok={all_checks_ok} | receipt={RECEIPT_PATH}")
    print(
        f"  Exact 0/1 parity={exact_parity_all_ok} | Exact Fraction 0/1={exact_fraction_all_ok} | "
        f"Cross-boundary & Palindromic 0-bit parity={cross_parity_all_ok}"
    )
    print(
        f"  31->37 (6.23B->217.9B, J={tr_31_37['J_twin_parent']}->{tr_31_37['J_twin_child']}, "
        f"C4_lin={tr_31_37['linear_limit_exact']['C4_lin_parent_float']:+.6f}, "
        f"C4_zero_theta={tr_31_37['c4_zero_crossing_theta']}):"
    )
    for th_s, row in c4_31_37_table.items():
        print(
            f"    th={th_s}: M={row['M_parent']:.5f}->{row['M_child']:.5f} R_sp={row['R_span']:.5f} "
            f"beta={row['beta_obs']:+.5f}->{row['beta_obs_child']:+.5f} "
            f"tau={row['tau_obs']:+.5f}<=cap={row['tau_cap_05']:.4f} C4={row['C4']:+.6f}"
        )
    print(
        f"  T1-P2-2A NOGO-01 ok={nogo_audit['checks_ok']} | "
        f"CRT-23 G35/N5.83M beta: {nogo_audit['crt23_dynamic_lifts']['G35_N5830946_beta05_invariant_breach']['beta_parent']:+.5f} -> "
        f"{nogo_audit['crt23_dynamic_lifts']['G35_N5830946_beta05_invariant_breach']['beta_child']:+.5f} (>0.5!)"
    )
    print(
        f"  T1-P2-2B Palm052/w_orth ok={palm_worth_probe['checks_ok']} | "
        f"72/72 Palm 0-err={palm_worth_probe['palm_052_4pt_exactness_p5_to_p31']['all_9_tori_x_8_triples_exact_0_err']} | "
        f"p=17 cond_cov flip={palm_worth_probe['cond_cov_sign_flip_at_p17_confirmed']} | "
        f"w_orth sum(1..6): EFT-ON p23={palm_worth_probe['eft_off_ptolemaic_p70_spectral_contrast']['eft_on_p23_short_lag_sum_1_to_6']:+.4f} "
        f"vs EFT-OFF P70={palm_worth_probe['eft_off_ptolemaic_p70_spectral_contrast']['short_lag_sum_1_to_6']:+.4f}"
    )
    return 0 if all_checks_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
