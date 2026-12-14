// Exact #163 CRT Lift 3-Channel Transition Decomposition Engine (v3.37A).
// Mission: P4-TP-SEAM-C-ZONE-S-SURVEY (Twin Primes Overlapping Survey 1 of 3).
//
// Zero Miller-Rabin, zero classical black-box prime oracles.
// Uses pure #016 integer-division pulses on TwinMinus/TwinPlus (6k-1, 6k+1)
// and exact #163 bitmask CRT phase promotion.
//
// Modes:
//   1mask <p1> ... <p_n> <p_{n+1}>
//       Exact full-period 4-channel lift D_n -> D_{n+1} from D_n gap cycle.
//   2mask <p1> ... <p_{n-1}> <p_n> <p_{n+1}>
//       Exact full-period 4-channel lift D_n -> D_{n+1} from D_{n-1} gap cycle
//       using simultaneous 64-bit bitmasks for (p_n, p_{n+1}).
//   tile3 <start> <count> <p1> ... <p_{n-2}> <p_{n-1}> <p_n> <p_{n+1}>
//       Exact deterministic slice lift D_n -> D_{n+1} over [start, start+count)
//       base D_{n-2} centers across ALL (p_{n-1}-2)*(p_n-2)*(p_{n+1}-2) CRT phases.
//   batch <tile41_count>
//       Single-pass deterministic batch for v3.37A:
//       - Exact full-period 4-channel lifts for ALL 9 steps 5->7 through 31->37
//       - Self-check: 1mask 29->31 (from D_29) == 2mask 29->31 (from D_23) with 0 diffs
//       - Exact deterministic tile on [0, tile41_count) of D_29 for BOTH D_37 (2mask)
//         and 37->41 (tile3), covering tile41_count * 39,585 exact lifted D_41 centers.

#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Slot = std::int64_t;

constexpr int WIDTH = 256;
using Slice = std::array<Mask, 2 * WIDTH>;

struct ChanCounts {
    std::vector<Slot> data;
    ChanCounts() : data(4 * WIDTH * WIDTH, 0) {}
    inline Slot& at(int ch, int a, int b) {
        return data[(std::size_t(ch) * WIDTH + std::size_t(a)) * WIDTH + std::size_t(b)];
    }
    inline Slot at(int ch, int a, int b) const {
        return data[(std::size_t(ch) * WIDTH + std::size_t(a)) * WIDTH + std::size_t(b)];
    }
};

static inline bool pulse(Slot p, Slot x) {
    assert(x > 0 && p > 0);
    return (x / p) != ((x - 1) / p);
}

static inline bool clear_slot(int p, Slot k) {
    return !pulse(p, 6 * k - 1) && !pulse(p, 6 * k + 1);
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

static std::vector<unsigned char> build_base_gaps(const std::vector<int>& bank, Slot& out_W) {
    Slot W = 1;
    std::vector<Slot> slots{1};
    std::vector<unsigned char> gaps;
    if (bank.empty()) {
        out_W = 1;
        return std::vector<unsigned char>{1};
    }
    for (std::size_t idx = 0; idx < bank.size(); ++idx) {
        const int q = bank[idx];
        if (idx + 1 == bank.size()) {
            gaps.reserve(slots.size() * std::size_t(q - 2));
            Slot start = 0;
            Slot prev = 0;
            for (int t = 0; t < q; ++t) {
                const Slot base = W * t;
                for (Slot r : slots) {
                    const Slot k = base + r;
                    if (!clear_slot(q, k)) continue;
                    if (start == 0) {
                        start = k;
                    } else {
                        const Slot g = k - prev;
                        assert(g > 0 && g < WIDTH);
                        gaps.push_back(static_cast<unsigned char>(g));
                    }
                    prev = k;
                }
            }
            const Slot wrap_g = start + Slot(q) * W - prev;
            assert(wrap_g > 0 && wrap_g < WIDTH);
            gaps.push_back(static_cast<unsigned char>(wrap_g));
            assert(gaps.size() == slots.size() * std::size_t(q - 2));
        } else {
            std::vector<Slot> next;
            next.reserve(slots.size() * std::size_t(q - 2));
            for (int t = 0; t < q; ++t) {
                const Slot base = W * t;
                for (Slot r : slots) {
                    const Slot k = base + r;
                    if (clear_slot(q, k)) next.push_back(k);
                }
            }
            assert(next.size() == slots.size() * std::size_t(q - 2));
            slots.swap(next);
        }
        W *= q;
    }
    out_W = W;
    return gaps;
}

// ---------------------------------------------------------------------------
// 1-Mask exact lift: D_n -> D_{n+1} directly from gaps of D_n
// ---------------------------------------------------------------------------
static ChanCounts run_1mask(const std::vector<unsigned char>& gaps, int p_new) {
    const Slice live = build_masks(p_new);
    const Slot N = Slot(gaps.size());
    const Mask open_all = live[WIDTH];
    assert(std::popcount(open_all) == p_new - 2);

    ChanCounts total;
    #pragma omp parallel
    {
        ChanCounts local;
        #pragma omp for schedule(static)
        for (Slot c = 0; c < N; ++c) {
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
                            local.at(ch, deltaL, deltaR) += std::popcount(hitR);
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
        {
            for (std::size_t idx = 0; idx < total.data.size(); ++idx)
                total.data[idx] += local.data[idx];
        }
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
};

static void visit2_right(
    const TwoMaskCtx& ctx, ChanCounts& out,
    Slot c, Slot i, int delta, Mask a, Mask b,
    int left_gap, int hL, int hR
) {
    while (a && b) {
        delta += (*ctx.gaps)[i];
        if (++i == ctx.N) i = 0;
        assert(delta < WIDTH);
        const Mask x = a & ctx.live1[WIDTH + delta];
        const Mask a_dead = a ^ x;
        if (x) {
            const Mask y = b & ctx.live2[WIDTH + delta];
            const Mask b_dead = b ^ y;
            if (y) {
                const int ch = classify_channel(hL, hR);
                out.at(ch, left_gap, delta) += Slot(std::popcount(x)) * Slot(std::popcount(y));
            }
            if (b_dead) {
                const int next_hR = (hR < 2) ? (hR + 1) : 2;
                if (a_dead) {
                    visit2_right(ctx, out, c, i, delta, x, b_dead, left_gap, hL, next_hR);
                } else {
                    a = x;
                    b = b_dead;
                    hR = next_hR;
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
    int hL
) {
    while (a && b) {
        if (i == 0) i = ctx.N;
        delta += (*ctx.gaps)[--i];
        assert(delta < WIDTH);
        const Mask x = a & ctx.live1[WIDTH - delta];
        const Mask a_dead = a ^ x;
        if (x) {
            const Mask y = b & ctx.live2[WIDTH - delta];
            const Mask b_dead = b ^ y;
            if (y) {
                visit2_right(ctx, out, c, c, 0, x, y, delta, hL, 0);
            }
            if (b_dead) {
                const int next_hL = (hL < 2) ? (hL + 1) : 2;
                if (a_dead) {
                    visit2_left(ctx, out, c, i, delta, x, b_dead, next_hL);
                } else {
                    a = x;
                    b = b_dead;
                    hL = next_hL;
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
    // Verify CRT bijectivity of (W_base mod p1, W_base mod p2)
    std::vector<Mask> seen(p1, 0);
    for (int j = 0; j < p1 * p2; ++j) {
        auto& row = seen[(Slot(j) * W_base) % p1];
        const Mask bit = Mask(1) << ((Slot(j) * W_base) % p2);
        assert(!(row & bit));
        row |= bit;
    }
    TwoMaskCtx ctx{&gaps, Slot(gaps.size()), build_masks(p1), build_masks(p2)};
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
            visit2_left(ctx, local, c, c, 0, open1, open2, 0);
        }
        #pragma omp critical
        {
            for (std::size_t idx = 0; idx < total.data.size(); ++idx)
                total.data[idx] += local.data[idx];
        }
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
};

static void visit3_right(
    const ThreeMaskCtx& ctx, ChanCounts& out,
    Slot c, Slot i, int delta, Mask a, Mask b, Mask d,
    int left_gap, int hL, int hR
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
            const Mask z = d & ctx.live3[WIDTH + delta];
            const Mask d_dead = d ^ z;
            if (z) {
                const int ch = classify_channel(hL, hR);
                out.at(ch, left_gap, delta) +=
                    Slot(std::popcount(x)) * Slot(std::popcount(y)) * Slot(std::popcount(z));
            }
            if (d_dead) {
                const int next_hR = (hR < 2) ? (hR + 1) : 2;
                visit3_right(ctx, out, c, i, delta, x, y, d_dead, left_gap, hL, next_hR);
            }
        }
        if (x && b_dead) {
            visit3_right(ctx, out, c, i, delta, x, b_dead, d, left_gap, hL, hR);
        }
        a = a_dead;
    }
}

static void visit3_left(
    const ThreeMaskCtx& ctx, ChanCounts& out,
    Slot c, Slot i, int delta, Mask a, Mask b, Mask d,
    int hL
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
            const Mask z = d & ctx.live3[WIDTH - delta];
            const Mask d_dead = d ^ z;
            if (z) {
                visit3_right(ctx, out, c, c, 0, x, y, z, delta, hL, 0);
            }
            if (d_dead) {
                const int next_hL = (hL < 2) ? (hL + 1) : 2;
                visit3_left(ctx, out, c, i, delta, x, y, d_dead, next_hL);
            }
        }
        if (x && b_dead) {
            visit3_left(ctx, out, c, i, delta, x, b_dead, d, hL);
        }
        a = a_dead;
    }
}

static ChanCounts run_tile3(
    const std::vector<unsigned char>& gaps,
    Slot start_idx, Slot tile_count,
    int p1, int p2, int p3
) {
    ThreeMaskCtx ctx{&gaps, Slot(gaps.size()), build_masks(p1), build_masks(p2), build_masks(p3)};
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
            visit3_left(ctx, local, c, c, 0, open1, open2, open3, 0);
        }
        #pragma omp critical
        {
            for (std::size_t idx = 0; idx < total.data.size(); ++idx)
                total.data[idx] += local.data[idx];
        }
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
    std::cout << "SECTION " << tag << ' ' << total_period << ' ' << total_open << ' '
              << ch_totals[0] << ' ' << ch_totals[1] << ' '
              << ch_totals[2] << ' ' << ch_totals[3] << '\n';
    for (int a = 1; a < WIDTH; ++a) {
        for (int b = 1; b < WIDTH; ++b) {
            const Slot c0 = res.at(0, a, b);
            const Slot c1 = res.at(1, a, b);
            const Slot c2 = res.at(2, a, b);
            const Slot c3 = res.at(3, a, b);
            if (c0 || c1 || c2 || c3) {
                std::cout << a << ' ' << b << ' ' << c0 << ' ' << c1 << ' ' << c2 << ' ' << c3 << '\n';
            }
        }
    }
    std::cout << "ENDSECTION " << tag << '\n';
}

static void assert_equal_counts(const ChanCounts& A, const ChanCounts& B) {
    assert(A.data == B.data);
}

static void run_batch(Slot tile41_count) {
    const std::vector<int> primes{5, 7, 11, 13, 17, 19, 23, 29};
    Slot W = 1;
    std::vector<Slot> slots{1};
    ChanCounts lift_29_31_2mask;

    // Build D_5 .. D_23 as slot vectors, emitting exact 1mask lifts 5->7 .. 23->29
    // plus 2mask 29->31 from D_23.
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
        const auto res = run_1mask(gaps, q_next);
        emit_section(
            std::to_string(q) + "->" + std::to_string(q_next),
            res, W * q_next, Slot(gaps.size()) * (q_next - 2)
        );
        if (q == 23) {
            // Also compute 29->31 via 2mask from D_23 for exact self-verification against 1mask from D_29
            lift_29_31_2mask = run_2mask_range(gaps, W, 29, 31, 0, Slot(gaps.size()));
        }
    }

    // Build D_29 directly into byte-gap array (214,708,725 bytes) from D_23 slots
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
    // Free D_23 slots before parallel work
    std::vector<Slot>().swap(slots);

    // Self-check: 1mask 29->31 (from D_29) MUST match 2mask 29->31 (from D_23) identically!
    const auto lift_29_31_1mask = run_1mask(gaps29, 31);
    assert_equal_counts(lift_29_31_1mask, lift_29_31_2mask);
    emit_section("29->31", lift_29_31_1mask, W29 * 31, Slot(gaps29.size()) * 29);

    // Exact full-period 31->37 via 2mask from D_29 (all 217,929,355,875 open centers!)
    const auto lift_31_37 = run_2mask_range(gaps29, W29, 31, 37, 0, Slot(gaps29.size()));
    emit_section("31->37", lift_31_37, W29 * 31 * 37, Slot(gaps29.size()) * 29 * 35);

    // Exact deterministic tile on [0, tile41_count) of D_29 for BOTH D_37 and 37->41
    if (tile41_count > 0) {
        const auto tile_31_37 = run_2mask_range(gaps29, W29, 31, 37, 0, tile41_count);
        emit_section("tile_31->37", tile_31_37, W29 * 31 * 37, tile41_count * 29 * 35);

        const auto tile_37_41 = run_tile3(gaps29, 0, tile41_count, 31, 37, 41);
        emit_section("tile_37->41", tile_37_41, W29 * 31 * 37 * 41, tile41_count * 29 * 35 * 39);
    }
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    if (argc < 2) {
        std::cerr << "Usage: tp_onestep_engine <batch|1mask|2mask|tile3> ...\n";
        return 2;
    }
    const std::string mode = argv[1];
    if (mode == "batch") {
        const Slot tile41_count = (argc >= 3) ? std::stoll(argv[2]) : 10000;
        run_batch(tile41_count);
        return 0;
    } else if (mode == "1mask") {
        std::vector<int> bank;
        for (int i = 2; i < argc; ++i) bank.push_back(std::stoi(argv[i]));
        assert(bank.size() >= 2);
        const int p_new = bank.back();
        bank.pop_back();
        Slot W_base = 1;
        auto gaps = build_base_gaps(bank, W_base);
        const auto res = run_1mask(gaps, p_new);
        emit_section("1mask", res, W_base * p_new, Slot(gaps.size()) * (p_new - 2));
        return 0;
    } else if (mode == "2mask") {
        std::vector<int> bank;
        for (int i = 2; i < argc; ++i) bank.push_back(std::stoi(argv[i]));
        assert(bank.size() >= 3);
        const int p2 = bank.back(); bank.pop_back();
        const int p1 = bank.back(); bank.pop_back();
        Slot W_base = 1;
        auto gaps = build_base_gaps(bank, W_base);
        const auto res = run_2mask_range(gaps, W_base, p1, p2, 0, Slot(gaps.size()));
        emit_section("2mask", res, W_base * p1 * p2, Slot(gaps.size()) * (p1 - 2) * (p2 - 2));
        return 0;
    } else if (mode == "tile3") {
        assert(argc >= 8);
        const Slot start_idx = std::stoll(argv[2]);
        const Slot tile_count = std::stoll(argv[3]);
        std::vector<int> bank;
        for (int i = 4; i < argc; ++i) bank.push_back(std::stoi(argv[i]));
        assert(bank.size() >= 4);
        const int p3 = bank.back(); bank.pop_back();
        const int p2 = bank.back(); bank.pop_back();
        const int p1 = bank.back(); bank.pop_back();
        Slot W_base = 1;
        auto gaps = build_base_gaps(bank, W_base);
        const auto res = run_tile3(gaps, start_idx, tile_count, p1, p2, p3);
        const Slot tile_open = tile_count * Slot(p1 - 2) * Slot(p2 - 2) * Slot(p3 - 2);
        emit_section("tile3", res, W_base * p1 * p2 * p3, tile_open);
        return 0;
    }
    std::cerr << "Unknown mode: " << mode << '\n';
    return 2;
}
