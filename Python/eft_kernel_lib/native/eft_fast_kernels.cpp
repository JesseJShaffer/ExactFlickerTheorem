/*
 * eft_fast_kernels.cpp — Programmatically Documented Exact-Integer C++17 Sweep Kernels
 * operating zero-copy over mmap'd Space #1 (`cardinal_spine.bin`, `prime_bank.bin`)
 * and Space #2 (`lemniscate_complex_spine.bin`).
 *
 * Compiled to `$EFT_SPACE_DIR/bin/libeft_native.so` (outside `.git`).
 * Every kernel preserves exact 64-bit / 128-bit integer arithmetic with zero floats
 * and is verified bit-for-bit against `eft_kernel_lib/ref/` and Lean 4.36 fixtures.
 */

#include <algorithm>
#include <cstdint>
#include <cstring>

#pragma pack(push, 1)
struct CardinalSpineRecord {
    uint32_t x;
    uint32_t y_owner;
    uint32_t z_owner_cof;
    uint32_t gpf;
    uint32_t z_gpf_cof;
    uint32_t y_square;
    uint32_t z_square;
    uint32_t sqrt_peeled_div;
    uint32_t sqrt_quot_shear;
    uint32_t rsc_R;
    uint32_t rsc_S;
    uint32_t rsc_C;
    uint32_t abs_D;
    uint32_t abs_T;
    uint32_t tau_count;
    uint32_t whole_base_H;
    uint8_t small_omega;
    uint8_t big_omega;
    uint8_t active_sqrt_owners;
    uint8_t species14_id;
    uint8_t native8_id;
    uint8_t pseudo9_id;
    uint8_t newton_ch3;
    uint8_t chi4_code;
    uint8_t mod30;
    uint8_t mod210;
    uint8_t flags;
    uint8_t coprime_mask_19up;
    uint8_t flog_val;
    uint8_t plog_val;
    uint8_t dyadic_bitlen;
    uint8_t padic_23;
};

struct LemniscateComplexRecord {
    uint64_t lemn_sq_norm_sq;
    uint64_t lemn_owner_norm_sq;
    uint64_t crescent_do_num;
    uint64_t crescent_denom;
    uint32_t gauss_a;
    uint32_t gauss_b;
    uint32_t eisen_a;
    uint32_t eisen_b;
    int32_t signed_bang0_x;
    int32_t neg_qr30_q;
    uint8_t quarter_phase;
    uint8_t rotor_re_code;
    uint8_t rotor_im_code;
    uint8_t liouville_code;
    uint8_t quadrant_4;
    uint8_t octant_8;
    uint8_t neg_defect30;
    uint8_t complex_flags;
};

struct WindowSummaryOut {
    uint64_t total_count;
    uint64_t prime_count;
    uint64_t square_count;
    uint64_t coprime30_count;
    uint64_t coprime210_count;
    uint64_t species14_counts[14];
    uint64_t native8_counts[9];
    uint64_t pseudo9_counts[9];
    uint64_t newton3_counts[4];
    uint64_t rotor_quad_counts[4];
    int64_t chi4_sum;
    int64_t liouville_sum;
};

struct GoldbachOMCReportOut {
    uint64_t M;
    uint64_t R_M_card;       // Universe 2: |R_M| = floor((M-1)/2)
    uint64_t G_M_card;       // PP witness count (including diagonal if M prime)
    uint64_t PC_card;        // Prime lo, Comp hi
    uint64_t CP_card;        // Comp lo, Prime hi
    uint64_t CC_card;        // Comp lo, Comp hi
    uint64_t K_strict;       // Universe 1: |P_E^<| (odd primes 3 <= p < M)
    uint64_t G_strict;       // Off-diagonal PP count
    uint64_t D_diag;         // 1 if M prime else 0
    uint64_t U_strict;       // Comp complements of P_E^<
    uint64_t paired_matrix_9x9[81]; // (native8_lo, native8_hi) exact counts
    uint64_t active_depth_hist[12]; // d_owner(E-p) histogram on P_E^<
};
#pragma pack(pop)

extern "C" {

/*
 * Fast exact window sweep over [lo, hi] reading Space #1 and Space #2 directly via mmap pointers.
 */
int eft_window_summary_sweep(
    const CardinalSpineRecord* card_base,
    const LemniscateComplexRecord* comp_base,
    uint32_t limit_N,
    uint32_t lo,
    uint32_t hi,
    WindowSummaryOut* out
) {
    if (!card_base || !comp_base || !out || lo > hi || hi > limit_N) return -1;
    std::memset(out, 0, sizeof(*out));
    for (uint32_t x = lo; x <= hi; ++x) {
        const CardinalSpineRecord& cr = card_base[x];
        const LemniscateComplexRecord& lr = comp_base[x];
        ++out->total_count;
        if (cr.flags & 1U) ++out->prime_count;
        if (cr.flags & (1U << 1)) ++out->square_count;
        if (cr.flags & (1U << 5)) ++out->coprime30_count;
        if (cr.flags & (1U << 6)) ++out->coprime210_count;
        if (cr.species14_id < 14U) ++out->species14_counts[cr.species14_id];
        if (cr.native8_id < 9U) ++out->native8_counts[cr.native8_id];
        if (cr.pseudo9_id < 9U) ++out->pseudo9_counts[cr.pseudo9_id];
        if (cr.newton_ch3 < 4U) ++out->newton3_counts[cr.newton_ch3];
        if (lr.quarter_phase < 4U) ++out->rotor_quad_counts[lr.quarter_phase];
        if (cr.chi4_code == 1U) ++out->chi4_sum;
        else if (cr.chi4_code == 2U) --out->chi4_sum;
        out->liouville_sum += (static_cast<int64_t>(lr.liouville_code) - 1);
    }
    return 0;
}

/*
 * Fast exact Universe 1 + Universe 2 Goldbach OMC/MUR paired census at E = 2M <= limit_N.
 */
int eft_goldbach_omc_census(
    const CardinalSpineRecord* card_base,
    uint32_t limit_N,
    uint32_t M,
    GoldbachOMCReportOut* out
) {
    if (!card_base || !out || M < 3U || 2U * M > limit_N) return -1;
    std::memset(out, 0, sizeof(*out));
    out->M = M;
    uint32_t first_r = (M + 1U) & 1U;
    uint32_t max_r = M - 3U;
    for (uint32_t r = first_r; r <= max_r; r += 2U) {
        uint32_t lo = M - r;
        uint32_t hi = M + r;
        const CardinalSpineRecord& cl = card_base[lo];
        const CardinalSpineRecord& ch = card_base[hi];
        bool lp = (cl.flags & 1U) != 0U;
        bool hp = (ch.flags & 1U) != 0U;
        ++out->R_M_card;
        if (lp && hp) ++out->G_M_card;
        else if (lp && !hp) ++out->PC_card;
        else if (!lp && hp) ++out->CP_card;
        else ++out->CC_card;

        uint32_t nl = cl.native8_id < 9U ? cl.native8_id : 0U;
        uint32_t nh = ch.native8_id < 9U ? ch.native8_id : 0U;
        ++out->paired_matrix_9x9[nl * 9U + nh];

        if (r == 0U) {
            out->D_diag = lp ? 1ULL : 0ULL;
        } else if (lp) {
            ++out->K_strict;
            if (hp) ++out->G_strict;
            else ++out->U_strict;
            uint32_t ad = ch.active_sqrt_owners < 12U ? ch.active_sqrt_owners : 11U;
            ++out->active_depth_hist[ad];
        }
    }
    return 0;
}

/*
 * Exact dynamic Wave-Flicker 4-channel transition between Wave j1 and Wave j2
 * on a fixed anchor width A (for j1*A + u, j2*A + u <= limit_N, u coprime to W_mask).
 */
int eft_wave_flicker_transition(
    const CardinalSpineRecord* card_base,
    uint32_t limit_N,
    uint32_t anchor_A,
    uint32_t coprime_W_bits, // bitmask of primes_19up required coprime (e.g. 0x07 for W=30, 0x0F for W=210)
    uint32_t j1,
    uint32_t j2,
    uint64_t out_metrics[8]  // [K, P_j1, P_j2, departing_primes, arriving_primes, owner_turnover, same_owner_comp, frontier_j2]
) {
    if (!card_base || !out_metrics) return -1;
    uint64_t base1 = static_cast<uint64_t>(j1) * anchor_A;
    uint64_t base2 = static_cast<uint64_t>(j2) * anchor_A;
    if (base1 + anchor_A > limit_N || base2 + anchor_A > limit_N) return -1;
    std::memset(out_metrics, 0, 8 * sizeof(uint64_t));

    for (uint32_t u = 1U; u < anchor_A; ++u) {
        if ((card_base[u].coprime_mask_19up & coprime_W_bits) != coprime_W_bits) continue;
        const CardinalSpineRecord& c1 = card_base[base1 + u];
        const CardinalSpineRecord& c2 = card_base[base2 + u];
        ++out_metrics[0]; // K
        bool p1 = (c1.flags & 1U) != 0U;
        bool p2 = (c2.flags & 1U) != 0U;
        uint32_t o1 = p1 ? 0U : c1.y_owner;
        uint32_t o2 = p2 ? 0U : c2.y_owner;
        if (p1) ++out_metrics[1];
        if (p2) ++out_metrics[2];
        if (p1 && !p2) ++out_metrics[3];
        if (!p1 && p2) ++out_metrics[4];
        if (o1 != o2) ++out_metrics[5];
        if (o1 != 0U && o1 == o2) ++out_metrics[6];
        if (o2 != 0U) {
            uint64_t o2_sq = static_cast<uint64_t>(o2) * o2;
            if (o2_sq >= base2 && o2_sq < base2 + anchor_A) ++out_metrics[7];
        }
    }
    return 0;
}

/*
 * Fast exact prime-gap scan over prime_bank[start_idx .. end_idx] computing
 * max_gap, gap_count, sum_gaps, sum_gap_sq (Burau quadratic gap energy E = sum d_i^2),
 * and twin_count (gap == 2).
 */
int eft_prime_gap_energy_scan(
    const uint32_t* prime_bank,
    uint32_t prime_count,
    uint32_t start_idx,
    uint32_t end_idx,
    uint64_t out_stats[6] // [gap_count, max_gap, max_gap_start_p, sum_gaps, sum_gap_sq, twin_count]
) {
    if (!prime_bank || !out_stats || end_idx >= prime_count || start_idx >= end_idx) return -1;
    std::memset(out_stats, 0, 6 * sizeof(uint64_t));
    for (uint32_t i = start_idx; i < end_idx; ++i) {
        uint64_t d = static_cast<uint64_t>(prime_bank[i + 1U] - prime_bank[i]);
        ++out_stats[0];
        if (d > out_stats[1]) {
            out_stats[1] = d;
            out_stats[2] = prime_bank[i];
        }
        out_stats[3] += d;
        out_stats[4] += d * d;
        if (d == 2ULL) ++out_stats[5];
    }
    return 0;
}

} // extern "C"
