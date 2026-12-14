// Exact #163 CRT Lift 4-Channel, Merge-Order & 3-Gap Anatomy Engine (v3.44A).
// Mission: P4-TP-V344A-ONESTEP-CRT-SURVEY-2 (Twin Primes Survey 2).
//
// Uses pure #016 integer-division pulses on TwinMinus/TwinPlus (6k-1, 6k+1)
// and exact #163 bitmask CRT phase promotion.
//
// Modes:
//   batch <tile41_count> <tile43_count>
//       Single-pass deterministic batch for v3.44A:
//       - Exact full-period 4-channel + merge-order + Ch2/Ch3 resonance provenance
//         for ALL 9 transitions 5->7 through 31->37 (217,929,355,875 centers at p=37)
//       - Exact full-period 3-gap (g0+g1, g2) and lag-2 (g0, g2) histograms for
//         ALL parent stages D_5 .. D_31 (self-verified 1mask == direct on D_29!)
//       - Self-checks:
//           * 1mask 29->31 (from D_29) == 2mask 29->31 (from D_23) [0 diffs]
//           * 1mask triple-stats D_29 (from D_23) == direct triple-stats D_29 [0 diffs]
//           * 4mask 19->23 (from D_11 with 13,17,19,23) == 1mask 19->23 [0 diffs]
//       - Exact deterministic CRT tiles:
//           * tile_31->37 & tile_37->41 on [0, tile41_count) of D_29
//           * tile_37->41_s & tile_41->43 on [0, tile43_count) of D_29

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Slot = std::int64_t;

constexpr int WIDTH = 256;
using Slice = std::array<Mask, 2 * WIDTH>;

struct ChanCounts {
    std::vector<Slot> data;          // 4 * WIDTH * WIDTH
    std::array<std::array<Slot, WIDTH>, 3> merge1d{}; // [k_bucket: 0->k=1, 1->k=2, 2->k>=3][h]
    std::array<Slot, 4> ch2_res{};   // 0: mod p==0, 1: ==a_p, 2: ==b_p, 3: other (must be 0!)
    Slot ch2_h11 = 0;
    Slot ch2_higher = 0;
    int ch2_min_inner = std::numeric_limits<int>::max();
    int ch3_min_merged = std::numeric_limits<int>::max();

    ChanCounts() : data(4 * WIDTH * WIDTH, 0) {}

    inline Slot& at(int ch, int a, int b) {
        return data[(std::size_t(ch) * WIDTH + std::size_t(a)) * WIDTH + std::size_t(b)];
    }
    inline Slot at(int ch, int a, int b) const {
        return data[(std::size_t(ch) * WIDTH + std::size_t(a)) * WIDTH + std::size_t(b)];
    }

    void merge_from(const ChanCounts& o) {
        for (std::size_t idx = 0; idx < data.size(); ++idx) data[idx] += o.data[idx];
        for (int k = 0; k < 3; ++k)
            for (int h = 0; h < WIDTH; ++h)
                merge1d[k][h] += o.merge1d[k][h];
        for (int i = 0; i < 4; ++i) ch2_res[i] += o.ch2_res[i];
        ch2_h11 += o.ch2_h11;
        ch2_higher += o.ch2_higher;
        ch2_min_inner = std::min(ch2_min_inner, o.ch2_min_inner);
        ch3_min_merged = std::min(ch3_min_merged, o.ch3_min_merged);
    }
};

struct TripleStats {
    std::vector<Slot> merge_pair; // (g0 + g1, g2)
    std::vector<Slot> lag2;       // (g0, g2)
    TripleStats() : merge_pair(WIDTH * WIDTH, 0), lag2(WIDTH * WIDTH, 0) {}
    inline Slot& mp(int s, int c) { return merge_pair[std::size_t(s) * WIDTH + std::size_t(c)]; }
    inline Slot& l2(int a, int c) { return lag2[std::size_t(a) * WIDTH + std::size_t(c)]; }
    inline Slot mp(int s, int c) const { return merge_pair[std::size_t(s) * WIDTH + std::size_t(c)]; }
    inline Slot l2(int a, int c) const { return lag2[std::size_t(a) * WIDTH + std::size_t(c)]; }
    void merge_from(const TripleStats& o) {
        for (std::size_t idx = 0; idx < merge_pair.size(); ++idx) {
            merge_pair[idx] += o.merge_pair[idx];
            lag2[idx] += o.lag2[idx];
        }
    }
};

static inline bool pulse(Slot p, Slot x) {
    assert(x > 0 && p > 0);
    return (x / p) != ((x - 1) / p);
}

static inline bool clear_slot(int p, Slot k) {
    return !pulse(p, 6 * k - 1) && !pulse(p, 6 * k + 1);
}

static inline int twin_arc_a(int p) {
    return (p % 3 == 1) ? (p - 1) / 3 : (p + 1) / 3;
}

static inline int twin_arc_b(int p) {
    return p - twin_arc_a(p);
}

static Slice build_masks(int p) {
    assert(p >= 5 && p <= 63);
    Slice res{};
    for (int d = -WIDTH; d < WIDTH; ++d) {
        for (int k = 0; k < p; ++k) {
            if (clear_slot(p, Slot(p) * WIDTH + k + d)) {
                res[WIDTH + d] |= (Mask(1) << k);
            }
        }
    }
    return res;
}

static inline int classify_channel(int hL, int hR) {
    if (hL == 0 && hR == 0) return 0; // Channel 0: Unchanged pair
    if (hL + hR == 1) return 1;       // Channel 1: Single-hit merge
    if (hL >= 1 && hR >= 1) return 2; // Channel 2a: Bilateral resonant double-merge
    return 3;                         // Channel 2b: One-sided multi-hit (>=2 on one side)
}

static inline void record_ch2_prov(
    ChanCounts& out, int p_new, int a_p, int b_p, int inner_sum, int hL, int hR, Slot cnt
) {
    const int rem = inner_sum % p_new;
    if (rem == 0) out.ch2_res[0] += cnt;
    else if (rem == a_p) out.ch2_res[1] += cnt;
    else if (rem == b_p) out.ch2_res[2] += cnt;
    else out.ch2_res[3] += cnt;
    if (hL == 1 && hR == 1) out.ch2_h11 += cnt;
    else out.ch2_higher += cnt;
    if (inner_sum < out.ch2_min_inner) out.ch2_min_inner = inner_sum;
}

static std::vector<unsigned char> slots_to_gaps(const std::vector<Slot>& slots, Slot W) {
    std::vector<unsigned char> gaps;
    gaps.reserve(slots.size());
    for (std::size_t i = 0; i + 1 < slots.size(); ++i) {
        const Slot g = slots[i + 1] - slots[i];
        assert(g > 0 && g < WIDTH);
        gaps.push_back(static_cast<unsigned char>(g));
    }
    const Slot wrap_g = slots[0] + W - slots.back();
    assert(wrap_g > 0 && wrap_g < WIDTH);
    gaps.push_back(static_cast<unsigned char>(wrap_g));
    return gaps;
}

static TripleStats compute_triple_stats_direct(const std::vector<unsigned char>& gaps) {
    const Slot N = Slot(gaps.size());
    TripleStats total;
    #pragma omp parallel
    {
        TripleStats local;
        #pragma omp for schedule(static)
        for (Slot i = 0; i < N; ++i) {
            const int g0 = gaps[i];
            const int g1 = gaps[(i + 1 == N) ? 0 : (i + 1)];
            const Slot i2 = (i + 2 >= N) ? (i + 2 - N) : (i + 2);
            const int g2 = gaps[i2];
            assert(g0 + g1 < WIDTH);
            local.mp(g0 + g1, g2) += 1;
            local.l2(g0, g2) += 1;
        }
        #pragma omp critical
        total.merge_from(local);
    }
    return total;
}

// Compute exact full-period TripleStats of D_{n+1} directly from gaps of D_n via 1-mask.
static TripleStats compute_triple_stats_1mask(const std::vector<unsigned char>& gaps, int p_new) {
    const Slice live = build_masks(p_new);
    const Slot N = Slot(gaps.size());
    const Mask open_all = live[WIDTH];
    assert(std::popcount(open_all) == p_new - 2);

    TripleStats total;
    #pragma omp parallel
    {
        TripleStats local;
        #pragma omp for schedule(static)
        for (Slot c = 0; c < N; ++c) {
            // c is the boundary between g1 (to the left) and g2 (to the right).
            // First find g1 (immediate left surviving gap) and g0 (second left surviving gap).
            Mask remL1 = open_all;
            int d1 = 0;
            Slot i = c;
            while (remL1) {
                if (i == 0) i = N;
                d1 += gaps[--i];
                assert(d1 < WIDTH);
                const Mask hitL1 = remL1 & live[WIDTH - d1];
                if (hitL1) {
                    Mask remL0 = hitL1;
                    int d0 = 0;
                    Slot i0 = i;
                    while (remL0) {
                        if (i0 == 0) i0 = N;
                        d0 += gaps[--i0];
                        assert(d0 + d1 < WIDTH);
                        const Mask hitL0 = remL0 & live[WIDTH - (d1 + d0)];
                        if (hitL0) {
                            // Now walk right from c to find g2
                            Mask remR = hitL0;
                            int d2 = 0;
                            Slot j = c;
                            while (remR) {
                                d2 += gaps[j];
                                if (++j == N) j = 0;
                                assert(d2 < WIDTH);
                                const Mask hitR = remR & live[WIDTH + d2];
                                if (hitR) {
                                    const Slot cnt = std::popcount(hitR);
                                    local.mp(d0 + d1, d2) += cnt;
                                    local.l2(d0, d2) += cnt;
                                    remR ^= hitR;
                                }
                            }
                            remL0 ^= hitL0;
                        }
                    }
                    remL1 ^= hitL1;
                }
            }
        }
        #pragma omp critical
        total.merge_from(local);
    }
    return total;
}

// ---------------------------------------------------------------------------
// 1-Mask exact lift: D_n -> D_{n+1} directly from gaps of D_n
// ---------------------------------------------------------------------------
static ChanCounts run_1mask(const std::vector<unsigned char>& gaps, int p_new) {
    const Slice live = build_masks(p_new);
    const Slot N = Slot(gaps.size());
    const Mask open_all = live[WIDTH];
    const int a_p = twin_arc_a(p_new);
    const int b_p = twin_arc_b(p_new);
    assert(std::popcount(open_all) == p_new - 2);

    ChanCounts total;
    #pragma omp parallel
    {
        ChanCounts local;
        #pragma omp for schedule(static)
        for (Slot c = 0; c < N; ++c) {
            const int first_left = gaps[(c == 0) ? (N - 1) : (c - 1)];
            const int first_right = gaps[c];
            const int inner_sum = first_left + first_right;

            Mask remL = open_all;
            int hL = 0;
            int deltaL = 0;
            Slot i = c;
            while (remL) {
                if (i == 0) i = N;
                deltaL += gaps[--i];
                assert(deltaL < WIDTH);
                const Mask hitL = remL & live[WIDTH - deltaL];
                if (hitL) {
                    const int cL = (hL < 2) ? hL : 2;
                    local.merge1d[cL][deltaL] += std::popcount(hitL);
                    Mask remR = hitL;
                    int hR = 0;
                    int deltaR = 0;
                    Slot j = c;
                    while (remR) {
                        deltaR += gaps[j];
                        if (++j == N) j = 0;
                        assert(deltaR < WIDTH);
                        const Mask hitR = remR & live[WIDTH + deltaR];
                        if (hitR) {
                            const int cR = (hR < 2) ? hR : 2;
                            const int ch = classify_channel(cL, cR);
                            const Slot cnt = std::popcount(hitR);
                            local.at(ch, deltaL, deltaR) += cnt;
                            if (ch == 2) {
                                record_ch2_prov(local, p_new, a_p, b_p, inner_sum, hL, hR, cnt);
                            } else if (ch == 3) {
                                const int mg = (hL >= 2) ? deltaL : deltaR;
                                if (mg < local.ch3_min_merged) local.ch3_min_merged = mg;
                            }
                            remR ^= hitR;
                        }
                        ++hR;
                    }
                    remL ^= hitL;
                }
                ++hL;
            }
        }
        #pragma omp critical
        total.merge_from(local);
    }
    return total;
}

// ---------------------------------------------------------------------------
// 2-Mask exact lift: D_n -> D_{n+1} from gaps of D_{n-1} using (p_n, p_{n+1})
// ---------------------------------------------------------------------------
struct TwoMaskCtx {
    const std::vector<unsigned char>* gaps;
    Slot N;
    Slice live1; // p_n
    Slice live2; // p_{n+1}
    int p2;
    int a_p2;
    int b_p2;
};

static void visit2_right(
    const TwoMaskCtx& ctx, ChanCounts& out,
    Slot c, Slot i, int delta, Mask a, Mask b,
    int left_gap, int hL, int hR, int inner_L, int inner_R
) {
    while (a && b) {
        delta += (*ctx.gaps)[i];
        if (++i == ctx.N) i = 0;
        assert(delta < WIDTH);
        const Mask x = a & ctx.live1[WIDTH + delta];
        const Mask a_dead = a ^ x;
        if (x) {
            const int cur_inner_R = (inner_R == 0) ? delta : inner_R;
            const Mask y = b & ctx.live2[WIDTH + delta];
            const Mask b_dead = b ^ y;
            if (y) {
                const int ch = classify_channel(hL, hR);
                const Slot cnt = Slot(std::popcount(x)) * Slot(std::popcount(y));
                out.at(ch, left_gap, delta) += cnt;
                if (ch == 2) {
                    record_ch2_prov(
                        out, ctx.p2, ctx.a_p2, ctx.b_p2, inner_L + cur_inner_R, hL, hR, cnt
                    );
                } else if (ch == 3) {
                    const int mg = (hL >= 2) ? left_gap : delta;
                    if (mg < out.ch3_min_merged) out.ch3_min_merged = mg;
                }
            }
            if (b_dead) {
                const int next_hR = (hR < 2) ? (hR + 1) : 2;
                if (a_dead) {
                    visit2_right(
                        ctx, out, c, i, delta, x, b_dead, left_gap, hL, next_hR, inner_L, cur_inner_R
                    );
                } else {
                    a = x;
                    b = b_dead;
                    hR = next_hR;
                    inner_R = cur_inner_R;
                    continue;
                }
            }
        }
        a = a_dead;
    }
}

static void visit2_left(
    const TwoMaskCtx& ctx, ChanCounts& out,
    Slot c, Slot i, int delta, Mask a, Mask b,
    int hL, int inner_L
) {
    while (a && b) {
        if (i == 0) i = ctx.N;
        delta += (*ctx.gaps)[--i];
        assert(delta < WIDTH);
        const Mask x = a & ctx.live1[WIDTH - delta];
        const Mask a_dead = a ^ x;
        if (x) {
            const int cur_inner_L = (inner_L == 0) ? delta : inner_L;
            const Mask y = b & ctx.live2[WIDTH - delta];
            const Mask b_dead = b ^ y;
            if (y) {
                const Slot cnt1d = Slot(std::popcount(x)) * Slot(std::popcount(y));
                out.merge1d[hL][delta] += cnt1d;
                visit2_right(ctx, out, c, c, 0, x, y, delta, hL, 0, cur_inner_L, 0);
            }
            if (b_dead) {
                const int next_hL = (hL < 2) ? (hL + 1) : 2;
                if (a_dead) {
                    visit2_left(ctx, out, c, i, delta, x, b_dead, next_hL, cur_inner_L);
                } else {
                    a = x;
                    b = b_dead;
                    hL = next_hL;
                    inner_L = cur_inner_L;
                    continue;
                }
            }
        }
        a = a_dead;
    }
}

static ChanCounts run_2mask_range(
    const std::vector<unsigned char>& gaps, Slot W_base, int p1, int p2,
    Slot start_idx, Slot count
) {
    std::vector<Mask> seen(p1, 0);
    for (int j = 0; j < p1 * p2; ++j) {
        auto& row = seen[(Slot(j) * W_base) % p1];
        const Mask bit = Mask(1) << ((Slot(j) * W_base) % p2);
        assert(!(row & bit));
        row |= bit;
    }
    TwoMaskCtx ctx{
        &gaps, Slot(gaps.size()), build_masks(p1), build_masks(p2),
        p2, twin_arc_a(p2), twin_arc_b(p2)
    };
    const Mask open1 = ctx.live1[WIDTH];
    const Mask open2 = ctx.live2[WIDTH];
    assert(std::popcount(open1) == p1 - 2 && std::popcount(open2) == p2 - 2);
    assert(0 <= start_idx && start_idx + count <= ctx.N);

    ChanCounts total;
    #pragma omp parallel
    {
        ChanCounts local;
        #pragma omp for schedule(static)
        for (Slot c = start_idx; c < start_idx + count; ++c) {
            visit2_left(ctx, local, c, c, 0, open1, open2, 0, 0);
        }
        #pragma omp critical
        total.merge_from(local);
    }
    return total;
}

// ---------------------------------------------------------------------------
// 3-Mask exact deterministic tile lift: D_n -> D_{n+1} from D_{n-2} (p1, p2, p3)
// ---------------------------------------------------------------------------
struct ThreeMaskCtx {
    const std::vector<unsigned char>* gaps;
    Slot N;
    Slice live1;
    Slice live2;
    Slice live3;
    int p3;
    int a_p3;
    int b_p3;
};

static void visit3_right(
    const ThreeMaskCtx& ctx, ChanCounts& out,
    Slot c, Slot i, int delta, Mask a, Mask b, Mask d,
    int left_gap, int hL, int hR, int inner_L, int inner_R
) {
    while (a && b && d) {
        delta += (*ctx.gaps)[i];
        if (++i == ctx.N) i = 0;
        assert(delta < WIDTH);
        const Mask x = a & ctx.live1[WIDTH + delta];
        const Mask a_dead = a ^ x;
        const Mask y = b & ctx.live2[WIDTH + delta];
        const Mask b_dead = b ^ y;
        if (x && y) {
            const int cur_inner_R = (inner_R == 0) ? delta : inner_R;
            const Mask z = d & ctx.live3[WIDTH + delta];
            const Mask d_dead = d ^ z;
            if (z) {
                const int ch = classify_channel(hL, hR);
                const Slot cnt =
                    Slot(std::popcount(x)) * Slot(std::popcount(y)) * Slot(std::popcount(z));
                out.at(ch, left_gap, delta) += cnt;
                if (ch == 2) {
                    record_ch2_prov(
                        out, ctx.p3, ctx.a_p3, ctx.b_p3, inner_L + cur_inner_R, hL, hR, cnt
                    );
                } else if (ch == 3) {
                    const int mg = (hL >= 2) ? left_gap : delta;
                    if (mg < out.ch3_min_merged) out.ch3_min_merged = mg;
                }
            }
            if (d_dead) {
                const int next_hR = (hR < 2) ? (hR + 1) : 2;
                visit3_right(
                    ctx, out, c, i, delta, x, y, d_dead, left_gap, hL, next_hR, inner_L, cur_inner_R
                );
            }
        }
        if (x && b_dead) {
            visit3_right(ctx, out, c, i, delta, x, b_dead, d, left_gap, hL, hR, inner_L, inner_R);
        }
        a = a_dead;
    }
}

static void visit3_left(
    const ThreeMaskCtx& ctx, ChanCounts& out,
    Slot c, Slot i, int delta, Mask a, Mask b, Mask d,
    int hL, int inner_L
) {
    while (a && b && d) {
        if (i == 0) i = ctx.N;
        delta += (*ctx.gaps)[--i];
        assert(delta < WIDTH);
        const Mask x = a & ctx.live1[WIDTH - delta];
        const Mask a_dead = a ^ x;
        const Mask y = b & ctx.live2[WIDTH - delta];
        const Mask b_dead = b ^ y;
        if (x && y) {
            const int cur_inner_L = (inner_L == 0) ? delta : inner_L;
            const Mask z = d & ctx.live3[WIDTH - delta];
            const Mask d_dead = d ^ z;
            if (z) {
                const Slot cnt1d =
                    Slot(std::popcount(x)) * Slot(std::popcount(y)) * Slot(std::popcount(z));
                out.merge1d[hL][delta] += cnt1d;
                visit3_right(ctx, out, c, c, 0, x, y, z, delta, hL, 0, cur_inner_L, 0);
            }
            if (d_dead) {
                const int next_hL = (hL < 2) ? (hL + 1) : 2;
                visit3_left(ctx, out, c, i, delta, x, y, d_dead, next_hL, cur_inner_L);
            }
        }
        if (x && b_dead) {
            visit3_left(ctx, out, c, i, delta, x, b_dead, d, hL, inner_L);
        }
        a = a_dead;
    }
}

static ChanCounts run_tile3(
    const std::vector<unsigned char>& gaps,
    Slot start_idx, Slot tile_count,
    int p1, int p2, int p3
) {
    ThreeMaskCtx ctx{
        &gaps, Slot(gaps.size()), build_masks(p1), build_masks(p2), build_masks(p3),
        p3, twin_arc_a(p3), twin_arc_b(p3)
    };
    const Mask open1 = ctx.live1[WIDTH];
    const Mask open2 = ctx.live2[WIDTH];
    const Mask open3 = ctx.live3[WIDTH];
    assert(std::popcount(open1) == p1 - 2);
    assert(std::popcount(open2) == p2 - 2);
    assert(std::popcount(open3) == p3 - 2);
    assert(0 <= start_idx && start_idx + tile_count <= ctx.N);

    ChanCounts total;
    #pragma omp parallel
    {
        ChanCounts local;
        #pragma omp for schedule(static)
        for (Slot c = start_idx; c < start_idx + tile_count; ++c) {
            visit3_left(ctx, local, c, c, 0, open1, open2, open3, 0, 0);
        }
        #pragma omp critical
        total.merge_from(local);
    }
    return total;
}

// ---------------------------------------------------------------------------
// 4-Mask exact deterministic tile lift: D_n -> D_{n+1} from D_{n-3} (p1,p2,p3,p4)
// ---------------------------------------------------------------------------
struct FourMaskCtx {
    const std::vector<unsigned char>* gaps;
    Slot N;
    Slice live1;
    Slice live2;
    Slice live3;
    Slice live4;
    int p4;
    int a_p4;
    int b_p4;
};

static void visit4_right(
    const FourMaskCtx& ctx, ChanCounts& out,
    Slot c, Slot i, int delta, Mask a, Mask b, Mask d, Mask e,
    int left_gap, int hL, int hR, int inner_L, int inner_R
) {
    while (a && b && d && e) {
        delta += (*ctx.gaps)[i];
        if (++i == ctx.N) i = 0;
        assert(delta < WIDTH);
        const Mask x = a & ctx.live1[WIDTH + delta];
        const Mask a_dead = a ^ x;
        const Mask y = b & ctx.live2[WIDTH + delta];
        const Mask b_dead = b ^ y;
        const Mask z = d & ctx.live3[WIDTH + delta];
        const Mask d_dead = d ^ z;
        if (x && y && z) {
            const int cur_inner_R = (inner_R == 0) ? delta : inner_R;
            const Mask w = e & ctx.live4[WIDTH + delta];
            const Mask e_dead = e ^ w;
            if (w) {
                const int ch = classify_channel(hL, hR);
                const Slot cnt =
                    Slot(std::popcount(x)) * Slot(std::popcount(y)) *
                    Slot(std::popcount(z)) * Slot(std::popcount(w));
                out.at(ch, left_gap, delta) += cnt;
                if (ch == 2) {
                    record_ch2_prov(
                        out, ctx.p4, ctx.a_p4, ctx.b_p4, inner_L + cur_inner_R, hL, hR, cnt
                    );
                } else if (ch == 3) {
                    const int mg = (hL >= 2) ? left_gap : delta;
                    if (mg < out.ch3_min_merged) out.ch3_min_merged = mg;
                }
            }
            if (e_dead) {
                const int next_hR = (hR < 2) ? (hR + 1) : 2;
                visit4_right(
                    ctx, out, c, i, delta, x, y, z, e_dead, left_gap, hL, next_hR,
                    inner_L, cur_inner_R
                );
            }
        }
        if (x && y && d_dead) {
            visit4_right(
                ctx, out, c, i, delta, x, y, d_dead, e, left_gap, hL, hR, inner_L, inner_R
            );
        }
        if (x && b_dead) {
            visit4_right(
                ctx, out, c, i, delta, x, b_dead, d, e, left_gap, hL, hR, inner_L, inner_R
            );
        }
        a = a_dead;
    }
}

static void visit4_left(
    const FourMaskCtx& ctx, ChanCounts& out,
    Slot c, Slot i, int delta, Mask a, Mask b, Mask d, Mask e,
    int hL, int inner_L
) {
    while (a && b && d && e) {
        if (i == 0) i = ctx.N;
        delta += (*ctx.gaps)[--i];
        assert(delta < WIDTH);
        const Mask x = a & ctx.live1[WIDTH - delta];
        const Mask a_dead = a ^ x;
        const Mask y = b & ctx.live2[WIDTH - delta];
        const Mask b_dead = b ^ y;
        const Mask z = d & ctx.live3[WIDTH - delta];
        const Mask d_dead = d ^ z;
        if (x && y && z) {
            const int cur_inner_L = (inner_L == 0) ? delta : inner_L;
            const Mask w = e & ctx.live4[WIDTH - delta];
            const Mask e_dead = e ^ w;
            if (w) {
                const Slot cnt1d =
                    Slot(std::popcount(x)) * Slot(std::popcount(y)) *
                    Slot(std::popcount(z)) * Slot(std::popcount(w));
                out.merge1d[hL][delta] += cnt1d;
                visit4_right(ctx, out, c, c, 0, x, y, z, w, delta, hL, 0, cur_inner_L, 0);
            }
            if (e_dead) {
                const int next_hL = (hL < 2) ? (hL + 1) : 2;
                visit4_left(ctx, out, c, i, delta, x, y, z, e_dead, next_hL, cur_inner_L);
            }
        }
        if (x && y && d_dead) {
            visit4_left(ctx, out, c, i, delta, x, y, d_dead, e, hL, inner_L);
        }
        if (x && b_dead) {
            visit4_left(ctx, out, c, i, delta, x, b_dead, d, e, hL, inner_L);
        }
        a = a_dead;
    }
}

static ChanCounts run_tile4(
    const std::vector<unsigned char>& gaps,
    Slot start_idx, Slot tile_count,
    int p1, int p2, int p3, int p4
) {
    FourMaskCtx ctx{
        &gaps, Slot(gaps.size()),
        build_masks(p1), build_masks(p2), build_masks(p3), build_masks(p4),
        p4, twin_arc_a(p4), twin_arc_b(p4)
    };
    const Mask open1 = ctx.live1[WIDTH];
    const Mask open2 = ctx.live2[WIDTH];
    const Mask open3 = ctx.live3[WIDTH];
    const Mask open4 = ctx.live4[WIDTH];
    assert(std::popcount(open1) == p1 - 2);
    assert(std::popcount(open2) == p2 - 2);
    assert(std::popcount(open3) == p3 - 2);
    assert(std::popcount(open4) == p4 - 2);
    assert(0 <= start_idx && start_idx + tile_count <= ctx.N);

    ChanCounts total;
    #pragma omp parallel
    {
        ChanCounts local;
        #pragma omp for schedule(static)
        for (Slot c = start_idx; c < start_idx + tile_count; ++c) {
            visit4_left(ctx, local, c, c, 0, open1, open2, open3, open4, 0, 0);
        }
        #pragma omp critical
        total.merge_from(local);
    }
    return total;
}

static void emit_section(
    const std::string& tag, const ChanCounts& res, Slot total_period, Slot total_open
) {
    std::array<Slot, 4> ch_totals{0, 0, 0, 0};
    for (int ch = 0; ch < 4; ++ch)
        for (int a = 1; a < WIDTH; ++a)
            for (int b = 1; b < WIDTH; ++b)
                ch_totals[ch] += res.at(ch, a, b);
    const Slot sum_open = ch_totals[0] + ch_totals[1] + ch_totals[2] + ch_totals[3];
    assert(sum_open == total_open);
    assert(res.ch2_res[3] == 0);
    assert(res.ch2_res[0] + res.ch2_res[1] + res.ch2_res[2] == ch_totals[2]);
    assert(res.ch2_h11 + res.ch2_higher == ch_totals[2]);

    // Check 1D merge totals match left marginal of 2D channels
    Slot sum1d = 0;
    for (int h = 1; h < WIDTH; ++h) {
        const Slot m1d = res.merge1d[0][h] + res.merge1d[1][h] + res.merge1d[2][h];
        Slot m2d = 0;
        for (int ch = 0; ch < 4; ++ch)
            for (int b = 1; b < WIDTH; ++b)
                m2d += res.at(ch, h, b);
        assert(m1d == m2d);
        sum1d += m1d;
    }
    assert(sum1d == total_open);

    const int min_inner = (ch_totals[2] > 0) ? res.ch2_min_inner : 0;
    const int min_ch3 = (ch_totals[3] > 0) ? res.ch3_min_merged : 0;

    std::cout << "SECTION " << tag << ' ' << total_period << ' ' << total_open << ' '
              << ch_totals[0] << ' ' << ch_totals[1] << ' '
              << ch_totals[2] << ' ' << ch_totals[3] << '\n';
    std::cout << "PROV " << res.ch2_res[0] << ' ' << res.ch2_res[1] << ' '
              << res.ch2_res[2] << ' ' << res.ch2_res[3] << ' '
              << res.ch2_h11 << ' ' << res.ch2_higher << ' '
              << min_inner << ' ' << min_ch3 << '\n';
    for (int h = 1; h < WIDTH; ++h) {
        const Slot k1 = res.merge1d[0][h];
        const Slot k2 = res.merge1d[1][h];
        const Slot k3 = res.merge1d[2][h];
        if (k1 || k2 || k3) {
            std::cout << "M " << h << ' ' << k1 << ' ' << k2 << ' ' << k3 << '\n';
        }
    }
    for (int a = 1; a < WIDTH; ++a) {
        for (int b = 1; b < WIDTH; ++b) {
            const Slot c0 = res.at(0, a, b);
            const Slot c1 = res.at(1, a, b);
            const Slot c2 = res.at(2, a, b);
            const Slot c3 = res.at(3, a, b);
            if (c0 || c1 || c2 || c3) {
                std::cout << "P " << a << ' ' << b << ' ' << c0 << ' ' << c1 << ' ' << c2 << ' ' << c3 << '\n';
            }
        }
    }
    std::cout << "ENDSECTION " << tag << '\n';
}

static void emit_triples(const std::string& tag, const TripleStats& ts, Slot expected_open) {
    Slot sum_mp = 0;
    Slot sum_l2 = 0;
    for (int a = 1; a < WIDTH; ++a) {
        for (int b = 1; b < WIDTH; ++b) {
            sum_mp += ts.mp(a, b);
            sum_l2 += ts.l2(a, b);
        }
    }
    assert(sum_mp == expected_open);
    assert(sum_l2 == expected_open);
    std::cout << "TRIPLE " << tag << ' ' << expected_open << '\n';
    for (int a = 1; a < WIDTH; ++a) {
        for (int b = 1; b < WIDTH; ++b) {
            const Slot m = ts.mp(a, b);
            const Slot l = ts.l2(a, b);
            if (m || l) {
                std::cout << "T " << a << ' ' << b << ' ' << m << ' ' << l << '\n';
            }
        }
    }
    std::cout << "ENDTRIPLE " << tag << '\n';
}

static void assert_equal_counts(const ChanCounts& A, const ChanCounts& B) {
    assert(A.data == B.data);
    assert(A.merge1d == B.merge1d);
    assert(A.ch2_res == B.ch2_res);
    assert(A.ch2_h11 == B.ch2_h11);
    assert(A.ch2_higher == B.ch2_higher);
    assert(A.ch2_min_inner == B.ch2_min_inner);
    assert(A.ch3_min_merged == B.ch3_min_merged);
}

static void run_batch(Slot tile41_count, Slot tile43_count) {
    const std::vector<int> primes{5, 7, 11, 13, 17, 19, 23, 29};
    Slot W = 1;
    std::vector<Slot> slots{1};
    ChanCounts lift_29_31_2mask;
    TripleStats ts_29_1mask;
    ChanCounts lift_19_23_4mask;

    for (std::size_t idx = 0; idx < 7; ++idx) {
        const int q = primes[idx];
        const int q_next = primes[idx + 1];
        std::vector<Slot> next_slots;
        next_slots.reserve(slots.size() * std::size_t(q - 2));
        for (int t = 0; t < q; ++t) {
            const Slot base = W * t;
            for (Slot r : slots) {
                const Slot k = base + r;
                if (clear_slot(q, k)) next_slots.push_back(k);
            }
        }
        assert(next_slots.size() == slots.size() * std::size_t(q - 2));
        slots.swap(next_slots);
        W *= q;

        const auto gaps = slots_to_gaps(slots, W);
        const auto ts = compute_triple_stats_direct(gaps);
        emit_triples(std::to_string(q), ts, Slot(gaps.size()));

        const auto res = run_1mask(gaps, q_next);
        emit_section(
            std::to_string(q) + "->" + std::to_string(q_next),
            res, W * q_next, Slot(gaps.size()) * (q_next - 2)
        );
        if (q == 11) {
            // Self-check 4-mask: D_11 with (13, 17, 19, 23) == 19->23 exact!
            lift_19_23_4mask = run_tile4(gaps, 0, Slot(gaps.size()), 13, 17, 19, 23);
        }
        if (q == 19) {
            assert_equal_counts(res, lift_19_23_4mask);
        }
        if (q == 23) {
            lift_29_31_2mask = run_2mask_range(gaps, W, 29, 31, 0, Slot(gaps.size()));
            ts_29_1mask = compute_triple_stats_1mask(gaps, 29);
        }
    }

    // Build D_29 directly into byte-gap array (214,708,725 bytes)
    std::vector<unsigned char> gaps29;
    gaps29.reserve(slots.size() * std::size_t(29 - 2));
    {
        Slot start = 0;
        Slot prev = 0;
        for (int t = 0; t < 29; ++t) {
            const Slot base = W * t;
            for (Slot r : slots) {
                const Slot k = base + r;
                if (!clear_slot(29, k)) continue;
                if (start == 0) {
                    start = k;
                } else {
                    const Slot g = k - prev;
                    assert(g > 0 && g < WIDTH);
                    gaps29.push_back(static_cast<unsigned char>(g));
                }
                prev = k;
            }
        }
        const Slot wrap_g = start + Slot(29) * W - prev;
        assert(wrap_g > 0 && wrap_g < WIDTH);
        gaps29.push_back(static_cast<unsigned char>(wrap_g));
        assert(gaps29.size() == slots.size() * std::size_t(29 - 2));
    }
    const Slot W29 = W * 29;
    std::vector<Slot>().swap(slots);

    // Self-check triple stats on D_29: 1mask from D_23 == direct from D_29!
    const auto ts_29_direct = compute_triple_stats_direct(gaps29);
    assert(ts_29_direct.merge_pair == ts_29_1mask.merge_pair);
    assert(ts_29_direct.lag2 == ts_29_1mask.lag2);
    emit_triples("29", ts_29_direct, Slot(gaps29.size()));

    // Exact full-period TripleStats of D_31 (6,226,553,025 centers) via 1mask on D_29!
    const auto ts_31 = compute_triple_stats_1mask(gaps29, 31);
    emit_triples("31", ts_31, Slot(gaps29.size()) * 29);

    // Self-check 29->31: 1mask == 2mask!
    const auto lift_29_31_1mask = run_1mask(gaps29, 31);
    assert_equal_counts(lift_29_31_1mask, lift_29_31_2mask);
    emit_section("29->31", lift_29_31_1mask, W29 * 31, Slot(gaps29.size()) * 29);

    // Exact full-period 31->37 (217,929,355,875 centers!)
    const auto lift_31_37 = run_2mask_range(gaps29, W29, 31, 37, 0, Slot(gaps29.size()));
    emit_section("31->37", lift_31_37, W29 * 31 * 37, Slot(gaps29.size()) * 29 * 35);

    // Exact deterministic #163 CRT tile for 37->41 on [0, tile41_count) of D_29
    if (tile41_count > 0) {
        const auto tile_31_37 = run_2mask_range(gaps29, W29, 31, 37, 0, tile41_count);
        emit_section("tile_31->37", tile_31_37, W29 * 31 * 37, tile41_count * 29 * 35);

        const auto tile_37_41 = run_tile3(gaps29, 0, tile41_count, 31, 37, 41);
        emit_section("tile_37->41", tile_37_41, W29 * 31 * 37 * 41, tile41_count * 29 * 35 * 39);
    }

    // Exact deterministic #163 CRT tile for 41->43 on [0, tile43_count) of D_29
    if (tile43_count > 0) {
        const auto tile_37_41_s = run_tile3(gaps29, 0, tile43_count, 31, 37, 41);
        emit_section(
            "tile43_37->41", tile_37_41_s, W29 * 31 * 37 * 41, tile43_count * 29 * 35 * 39
        );

        const auto tile_41_43 = run_tile4(gaps29, 0, tile43_count, 31, 37, 41, 43);
        emit_section(
            "tile43_41->43", tile_41_43, W29 * 31 * 37 * 41 * 43,
            tile43_count * 29 * 35 * 39 * 41
        );
    }
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    if (argc < 2) {
        std::cerr << "Usage: tp_survey2_engine batch <tile41_count> <tile43_count>\n";
        return 2;
    }
    const std::string mode = argv[1];
    if (mode == "batch") {
        const Slot tile41_count = (argc >= 3) ? std::stoll(argv[2]) : 20000;
        const Slot tile43_count = (argc >= 4) ? std::stoll(argv[3]) : 500;
        run_batch(tile41_count, tile43_count);
        return 0;
    }
    std::cerr << "Unknown mode: " << mode << '\n';
    return 2;
}
