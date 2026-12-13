// Exact integer EFT factor-readout engine for v3.36B Legendre Shield Survey 2.
// Implements exact compiled definitions from:
//   - Goldbach/Research/LegendreM7/{WideLeakYRoughCutoffs,MultiRulerShieldFallback,LegendreM7AShieldBridgeCapstone}.lean
//   - Goldbach/Research/JhObstruction/{JhBoard,JhShellGrid,JhSquareGap,JhWide,JhHeadSteps,JhHeadTurnover,JhM6Split,JhM6Trough}.lean
//   - Goldbach/Research/AlphaZeroBounds/Ext03PadeF28Supremum.lean
//   - Goldbach/Research/FLogCurves/ExtremisScales.lean
//   - Goldbach/Research/PronicPairBudget/PronicRungBracket.lean
//   - research/CleanRoom_EFTNativeWaveClosure/LeastBankShadowPairing.lean (GEM-07(c))
//
// Zero floating-point arithmetic anywhere. All prime generation uses EFT #171 wave propagation
// and #013/#163 exact pulse divisibility. All wave indices t use 64-bit int64_t (supports W=9,699,690).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using std::array;
using std::cin;
using std::cout;
using std::max;
using std::min;
using std::string;
using std::vector;

using I = int64_t;
using U128 = unsigned __int128;

static inline bool pulse(I p, I x) {
    return x / p != (x - 1) / p;
}

static inline I isqrt64(I n) {
    if (n <= 0) return 0;
    I lo = 0, hi = min<I>(n, 3037000499LL) + 1;
    while (lo + 1 < hi) {
        I mid = lo + (hi - lo) / 2;
        if (mid <= n / mid) lo = mid;
        else hi = mid;
    }
    return lo;
}

static inline I icbrt64(I n) {
    if (n <= 0) return 0;
    I lo = 0, hi = min<I>(n, 2097151LL) + 1;
    while (lo + 1 < hi) {
        I mid = lo + (hi - lo) / 2;
        if ((U128)mid * (U128)mid * (U128)mid <= (U128)n) lo = mid;
        else hi = mid;
    }
    return lo;
}

static inline bool ratio_gt(I a1, I b1, I a2, I b2) {
    return (U128)a1 * (U128)b2 > (U128)a2 * (U128)b1;
}

static string u128_to_str(U128 v) {
    if (v == 0) return "0";
    string s;
    while (v > 0) {
        s.push_back((char)('0' + (int)(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static vector<int> parse_csv_ints(const string& s) {
    vector<int> out;
    size_t pos = 0;
    while (pos < s.size()) {
        size_t comma = s.find(',', pos);
        string tok = (comma == string::npos) ? s.substr(pos) : s.substr(pos, comma - pos);
        if (!tok.empty()) out.push_back(std::stoi(tok));
        if (comma == string::npos) break;
        pos = comma + 1;
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

// #171 wave-bank prime generator up to limit (using W0 = 30 unit mask + #163 phase stepping).
static vector<int> build_prime_bank(int limit) {
    vector<int> primes;
    if (limit < 2) return primes;
    const int base_p[3] = {2, 3, 5};
    for (int p : base_p) if (p <= limit) primes.push_back(p);
    if (limit < 7) return primes;

    int root = (int)isqrt64(limit);
    vector<int> seed = {2, 3, 5};
    for (int x = 7; x <= root; x += 2) {
        if (pulse(3, x) || pulse(5, x)) continue;
        bool ok = true;
        for (size_t i = 3; i < seed.size(); ++i) {
            int p = seed[i];
            if ((I)p * p > x) break;
            if (pulse(p, x)) { ok = false; break; }
        }
        if (ok) seed.push_back(x);
    }
    if (limit <= root) return seed;

    const int SEG = 1 << 18; // 262144 odd ints = span 524288
    vector<uint8_t> comp(SEG);
    for (int lo = 7; lo <= limit; lo += 2 * SEG) {
        int hi = min(limit, lo + 2 * SEG - 2);
        int cnt = (hi - lo) / 2 + 1;
        std::fill(comp.begin(), comp.begin() + cnt, 0);
        for (size_t i = 1; i < seed.size(); ++i) {
            int p = seed[i];
            I p2 = (I)p * p;
            if (p2 > hi) break;
            I start = max<I>(p2, ((lo + p - 1) / p) * (I)p);
            if ((start & 1) == 0) start += p;
            for (I x = start; x <= hi; x += 2LL * p) {
                comp[(size_t)((x - lo) >> 1)] = 1;
            }
        }
        for (int idx = 0; idx < cnt; ++idx) {
            if (!comp[idx]) primes.push_back(lo + 2 * idx);
        }
    }
    return primes;
}

struct Slot {
    I rem;
    uint32_t lpf;
    uint32_t late1;
    uint32_t late2;
    uint8_t early_cnt;
    uint8_t omega;
    // bit 0: sqfree_x, bit 1: is_square_x, bit 2: late1_sq (late1^2 | x), bit 3: has_sq_le_z
    uint8_t flags;
};

struct UnitGrid {
    int W, q, base_p, C;
    vector<int> unit;
    vector<int> rank; // rank[r] = # unit residues < r, rank[W] = C

    UnitGrid(int W_, const vector<int>& bank) : W(W_), q(0), base_p(0), C(0), rank(W_ + 1, 0) {
        int a = 1;
        for (int p : bank) {
            if (a == W) { q = p; break; }
            base_p = p;
            a *= p;
        }
        assert(a == W && q >= 5);
        for (int r = 1; r < W; ++r) {
            rank[r] = C;
            bool clear = true;
            for (int p : bank) {
                if (p >= q) break;
                if (pulse(p, r)) { clear = false; break; }
            }
            if (clear) { unit.push_back(r); ++C; }
        }
        rank[W] = C;
    }

    inline I position(I u) const {
        return (u / W) * C + rank[(size_t)(u % W)];
    }

    inline bool is_unit_rem(int r) const {
        return rank[(size_t)(r + 1)] > rank[(size_t)r];
    }

    // Factor every unit slot x in waves [tile_lo, tile_end) using primes [q, isqrt(R)].
    // 64-bit tile_lo / tile_end supports W = 9,699,690 (t up to 2.05e10).
    void factor_tile(I tile_lo, I tile_end, I z, const vector<int>& bank,
                     vector<Slot>& slots, I& op_hits) const {
        const int nw = (int)(tile_end - tile_lo);
        const size_t nslots = (size_t)nw * (size_t)C;
        slots.resize(nslots);
        for (int dw = 0; dw < nw; ++dw) {
            I base_x = (tile_lo + dw) * W;
            Slot* row = slots.data() + (size_t)dw * C;
            for (int j = 0; j < C; ++j) {
                row[j] = {base_x + unit[j], 0, 0, 0, 0, 0, 3}; // sqfree=1, is_sq=1
            }
        }
        const I L = tile_lo * W;
        const I R = tile_end * W - 1;
        for (int p : bank) {
            if (p < q) continue;
            if ((I)p * p > R) break;
            I u_lo = max<I>(p, (L - 1) / p + 1);
            I u_hi = R / p;
            if (u_lo > u_hi) continue;
            const bool is_early = (p <= z);
            const I p_p2 = (I)p * (p + 2);

            auto apply_hit = [&](I u) {
                I x = (I)p * u;
                int dw = (int)(x / W - tile_lo);
                int r = (int)(x - (tile_lo + dw) * W);
                Slot& s = slots[(size_t)dw * C + rank[(size_t)r]];
                if (s.lpf == 0) s.lpf = (uint32_t)p;
                uint8_t e = 0;
                do {
                    s.rem /= p;
                    ++e;
                } while (pulse(p, s.rem));
                s.omega = (uint8_t)(s.omega + e);
                if (e >= 2) {
                    s.flags &= (uint8_t)~1;
                    if (is_early) s.flags |= 8;
                }
                if (e & 1) s.flags &= (uint8_t)~2;
                if (is_early) {
                    s.early_cnt++;
                } else {
                    assert(e <= 2);
                    if (x >= p_p2) {
                        if (s.late1 == 0) {
                            s.late1 = (uint32_t)p;
                            if (e == 2) s.flags |= 4;
                        } else {
                            assert(s.late2 == 0 && e == 1);
                            s.late2 = (uint32_t)p;
                        }
                    }
                }
                ++op_hits;
            };

            if (u_lo == u_hi) {
                int r = (int)(u_lo % W);
                if (is_unit_rem(r)) apply_hit(u_lo);
                continue;
            }
            I first = position(u_lo);
            I last = position(u_hi + 1);
            I offset = (first / C) * W;
            int j = (int)(first % C);
            for (I i = first; i < last; ++i) {
                I u = offset + unit[j];
                if (++j == C) { j = 0; offset += W; }
                apply_hit(u);
            }
        }
        for (size_t idx = 0; idx < nslots; ++idx) {
            Slot& s = slots[idx];
            if (s.rem > 1) {
                if (s.lpf == 0) s.lpf = (uint32_t)min<I>(s.rem, (I)std::numeric_limits<uint32_t>::max());
                s.omega++;
                s.flags &= (uint8_t)~2;
            }
        }
    }
};

// ============================================================================
// SUBCOMMAND 1: scan (Probe 2.1 + Probe 2.4 + Survey 1 overlap + W=9,699,690)
// ============================================================================
struct WideHit {
    int wi;          // relative wave index in slice
    int p;
    uint16_t bucket; // heads[bucket-1] < lpf <= heads[bucket]
    uint8_t species; // 0: om2_semi, 1: om2_sq, 2: om3, 3: om4+
    uint8_t sqfree_x;
};

struct HeadStats {
    I spill_sum = 0;
    I near_sum = 0;
    I sp[4] = {0, 0, 0, 0};
    I cube_sp[4] = {0, 0, 0, 0};
    I noncube_sp[4] = {0, 0, 0, 0};
    I sqfree_x_spill = 0;
    I nonsqfree_x_spill = 0;

    I live_split = 0;
    I no_X_split = 0;
    I min_margin_split = (1LL << 60);
    I min_margin_split_t = 0;
    I max_R_num = -1, max_R_den = 1;
    I max_R_t = 0;

    I split_troughs = 0;
    I trough_max_R_num = -1, trough_max_R_den = 1;
    I trough_max_R_t = 0;
    I trough_min_margin = (1LL << 60);
    I trough_min_margin_t = 0;

    I live_unsplit = 0;
    I no_X_unsplit = 0;
    I min_margin_unsplit = (1LL << 60);
    I min_margin_unsplit_t = 0;
    I max_Runsplit_num = -1, max_Runsplit_den = 1;
    I max_Runsplit_t = 0;

    I trimmed_sources_sum = 0;

    I last_t = 0;
    I prior_m = 0;
    bool possible = false;
    I prev_P = 1, prev_spill = 0;

    void finish_stream() {
        if (possible) {
            ++split_troughs;
            if (prior_m < trough_min_margin) {
                trough_min_margin = prior_m;
                trough_min_margin_t = last_t;
            }
            if (trough_max_R_num < 0 || ratio_gt(prev_spill, prev_P, trough_max_R_num, trough_max_R_den)) {
                trough_max_R_num = prev_spill;
                trough_max_R_den = prev_P;
                trough_max_R_t = last_t;
            }
        }
        possible = false;
        last_t = 0;
    }

    void add_block(I t, I P, I X, I wide, I near, I trimmed_src) {
        spill_sum += wide;
        near_sum += near;
        trimmed_sources_sum += trimmed_src;

        I m_split = P - wide;
        if (wide < P) ++live_split;
        if (wide + X < P) ++no_X_split;
        if (m_split < min_margin_split) {
            min_margin_split = m_split;
            min_margin_split_t = t;
        }
        if (max_R_num < 0 || ratio_gt(wide, P, max_R_num, max_R_den)) {
            max_R_num = wide;
            max_R_den = P;
            max_R_t = t;
        }

        if (t != last_t + 1) finish_stream();
        if (possible && prior_m <= m_split) {
            ++split_troughs;
            if (prior_m < trough_min_margin) {
                trough_min_margin = prior_m;
                trough_min_margin_t = last_t;
            }
            if (trough_max_R_num < 0 || ratio_gt(prev_spill, prev_P, trough_max_R_num, trough_max_R_den)) {
                trough_max_R_num = prev_spill;
                trough_max_R_den = prev_P;
                trough_max_R_t = last_t;
            }
        }
        possible = (last_t == 0) || (m_split < prior_m);
        prior_m = m_split;
        prev_P = P;
        prev_spill = wide;
        last_t = t;

        I head_sp = wide + near;
        I m_un = P - head_sp;
        if (head_sp < P) ++live_unsplit;
        if (head_sp + X < P) ++no_X_unsplit;
        if (m_un < min_margin_unsplit) {
            min_margin_unsplit = m_un;
            min_margin_unsplit_t = t;
        }
        if (max_Runsplit_num < 0 || ratio_gt(head_sp, P, max_Runsplit_num, max_Runsplit_den)) {
            max_Runsplit_num = head_sp;
            max_Runsplit_den = P;
            max_Runsplit_t = t;
        }
    }
};

struct ScopeScan {
    I nblocks = 0;
    I sum_S = 0, sum_H = 0, sum_X = 0, sum_P = 0, sum_B = 0;
    I raw_late_sources = 0;
    I wide_only_sources = 0;
    vector<HeadStats> hs;
    explicit ScopeScan(int ny) : hs(ny) {}
};

// Fast pi(x) via binary search in prime bank (no huge O(sqrt_U) array needed for W=9,699,690!)
static inline I pi_bank(const vector<int>& bank, I x) {
    if (x < 2) return 0;
    int cap = (int)min<I>(x, (I)bank.back());
    return (I)(std::upper_bound(bank.begin(), bank.end(), cap) - bank.begin());
}

struct SliceOut {
    I s_lo, s_hi;
    vector<int> w_S, w_H, w_X, w_P, w_B;
    vector<int> w_wide, w_near;
    vector<WideHit> hits;
    I op_hits = 0;
};

static int cmd_scan(int argc, char** argv) {
    // args: scan W h T z fresh head_csv [threads]
    assert(argc == 8 || argc == 9);
    const int W = std::stoi(argv[2]);
    const int h = std::stoi(argv[3]);
    const I T = std::stoll(argv[4]);
    const int z = std::stoi(argv[5]);
    const I fresh = std::stoll(argv[6]);
    const vector<int> req_heads = parse_csv_ints(argv[7]);
    const int nthreads = (argc == 9) ? max(1, std::stoi(argv[8])) : 1;

    const I U_max = (T + h) * (I)W - 1;
    assert((U128)z * z * z <= (U128)U_max && (U128)U_max < (U128)(z + 1) * (z + 1) * (z + 1));

    vector<std::pair<I, I>> slices;
    {
        I lo, hi;
        while (cin >> lo >> hi) {
            assert(lo >= 1 && lo <= hi && hi <= T);
            slices.push_back({lo, hi});
        }
    }
    assert(!slices.empty());

    // Build prime bank up to sqrt of max U actually touched by slices (always <= U_max)
    I max_slice_hi = 0;
    for (auto [lo, hi] : slices) max_slice_hi = max(max_slice_hi, hi);
    const I U_slice_max = (max_slice_hi + h) * (I)W - 1;
    const int sqrt_U = (int)isqrt64(U_slice_max);

    vector<int> bank = build_prime_bank(sqrt_U);
    UnitGrid grid(W, bank);

    const I pi_z = pi_bank(bank, z);
    auto late_cnt = [&](I top) -> I {
        if (top <= z) return 0;
        return max<I>(0, pi_bank(bank, top) - pi_z);
    };

    // Build sorted integer head list: always starts at grid.base_p and ends at z,
    // plus every requested integer head in [grid.base_p, z].
    vector<int> heads;
    heads.push_back(grid.base_p);
    for (int y : req_heads) {
        if (y >= grid.base_p && y <= z) heads.push_back(y);
    }
    heads.push_back(z);
    std::sort(heads.begin(), heads.end());
    heads.erase(std::unique(heads.begin(), heads.end()), heads.end());
    const int ny = (int)heads.size();

    vector<uint16_t> bucket(z + 1, 0);
    for (int p : bank) {
        if (p < grid.q) continue;
        if (p > z) break;
        int idx = (int)(std::lower_bound(heads.begin(), heads.end(), p) - heads.begin());
        assert(idx > 0 && idx < ny);
        bucket[p] = (uint16_t)idx;
    }

    vector<U128> sq_y(ny), cube_y(ny);
    for (int i = 0; i < ny; ++i) {
        U128 y1 = (U128)(heads[i] + 1);
        sq_y[i] = y1 * y1;
        cube_y[i] = sq_y[i] * y1;
    }

    // Cache-friendly tile size: ~400K-750K slots (10-18MB, fits in L3 cache!) for W <= 510,510; full slice (8 waves) for W = 9,699,690
    const int tile_waves = (W > 1000000) ? max(h + 2, 8)
                         : (W >= 500000) ? 8
                         : max(h + 4, min(16384, max(16, 400000 / grid.C)));

    // Process slices (parallelized across slices if nthreads > 1, merged deterministically in slice order)
    vector<SliceOut> souts(slices.size());
    auto process_slice = [&](size_t si) {
        auto [s_lo, s_hi] = slices[si];
        SliceOut& so = souts[si];
        so.s_lo = s_lo;
        so.s_hi = s_hi;
        const I w_start = s_lo;
        const I w_end = s_hi + h;
        const int nw_total = (int)(w_end - w_start);
        so.w_S.assign(nw_total, 0);
        so.w_H.assign(nw_total, 0);
        so.w_X.assign(nw_total, 0);
        so.w_P.assign(nw_total, 0);
        so.w_B.assign(nw_total, 0);
        so.w_wide.assign((size_t)nw_total * ny, 0);
        so.w_near.assign((size_t)nw_total * ny, 0);

        vector<Slot> slots;
        for (I t0 = w_start; t0 < w_end; t0 += tile_waves) {
            I t1 = min(w_end, t0 + tile_waves);
            grid.factor_tile(t0, t1, z, bank, slots, so.op_hits);
            for (I w = t0; w < t1; ++w) {
                const int wi = (int)(w - w_start);
                const Slot* row = slots.data() + (size_t)(w - t0) * grid.C;
                int S = 0, H = 0, X = 0, P = 0, B = 0;
                int* wb = so.w_wide.data() + (size_t)wi * ny;
                int* nb = so.w_near.data() + (size_t)wi * ny;
                for (int j = 0; j < grid.C; ++j) {
                    const Slot& s = row[j];
                    const bool is_sq = (s.flags & 2) != 0;
                    if (!is_sq) {
                        ++S;
                        H += s.early_cnt;
                        if (s.early_cnt > 1) X += (s.early_cnt - 1);
                        if (s.omega == 1) ++P;
                    }
                    const I x = w * (I)W + grid.unit[j];
                    const uint32_t lates[2] = {s.late1, s.late2};
                    for (int li = 0; li < 2; ++li) {
                        int p = (int)lates[li];
                        if (!p) break;
                        I u = x / p;
                        if (s.omega == 2) {
                            ++B;
                        } else {
                            assert(s.omega >= 3 && s.lpf >= (uint32_t)grid.q && s.lpf <= (uint32_t)z);
                            uint16_t b = bucket[s.lpf];
                            assert(b > 0 && b < ny);
                            if (u < 2LL * p) {
                                ++nb[b];
                            } else {
                                ++wb[b];
                                uint8_t sp_code;
                                if (s.omega == 3) {
                                    sp_code = (u == (I)s.lpf * (I)s.lpf) ? 1 : 0;
                                } else if (s.omega == 4) {
                                    sp_code = 2;
                                } else {
                                    sp_code = 3;
                                }
                                so.hits.push_back({wi, p, b, sp_code, (uint8_t)(s.flags & 1)});
                            }
                        }
                    }
                }
                assert(P + H + B == S + X);
                so.w_S[wi] = S; so.w_H[wi] = H; so.w_X[wi] = X; so.w_P[wi] = P; so.w_B[wi] = B;
            }
        }
    };

    if (nthreads <= 1 || slices.size() <= 1) {
        for (size_t si = 0; si < slices.size(); ++si) process_slice(si);
    } else {
        int nt = min(nthreads, (int)slices.size());
        vector<std::thread> ths;
        for (int tid = 0; tid < nt; ++tid) {
            ths.emplace_back([&, tid, nt]() {
                for (size_t si = (size_t)tid; si < slices.size(); si += (size_t)nt) {
                    process_slice(si);
                }
            });
        }
        for (auto& th : ths) th.join();
    }

    ScopeScan scopes[2] = {ScopeScan(ny), ScopeScan(ny)};
    I total_op_hits = 0;
    I total_cube_asserts = 0;

    // Also record first fresh_gap block detail for independent verification (especially W=9,699,690!)
    bool got_sample_fg = false;
    I sample_t = 0, sample_S = 0, sample_H = 0, sample_X = 0, sample_P = 0, sample_B = 0;
    vector<I> sample_wide(ny, 0), sample_near(ny, 0);

    for (size_t si = 0; si < slices.size(); ++si) {
        const SliceOut& so = souts[si];
        total_op_hits += so.op_hits;
        const I s_lo = so.s_lo, s_hi = so.s_hi;
        const int nb_slice = (int)(s_hi - s_lo + 1);

        vector<uint8_t> is_fg(nb_slice, 0);
        I root = isqrt64(s_lo * (I)W - 1);
        for (int idx = 0; idx < nb_slice; ++idx) {
            I t = s_lo + idx;
            I L = t * (I)W, U = (t + h) * (I)W - 1;
            while ((U128)(root + 1) * (U128)(root + 1) < (U128)L) ++root;
            bool gap = (U128)(root + 1) * (U128)(root + 1) > (U128)U;
            if (gap && t >= fresh) is_fg[idx] = 1;
        }

        I cur_S = 0, cur_H = 0, cur_X = 0, cur_P = 0, cur_B = 0;
        vector<int> cur_w(ny, 0), cur_n(ny, 0);
        for (int i = 0; i < h; ++i) {
            cur_S += so.w_S[i]; cur_H += so.w_H[i]; cur_X += so.w_X[i]; cur_P += so.w_P[i]; cur_B += so.w_B[i];
            for (int k = 0; k < ny; ++k) {
                cur_w[k] += so.w_wide[(size_t)i * ny + k];
                cur_n[k] += so.w_near[(size_t)i * ny + k];
            }
        }

        for (int idx = 0; idx < nb_slice; ++idx) {
            I t = s_lo + idx;
            I U = (t + h) * (I)W - 1;
            I r_late = late_cnt(isqrt64(U));
            I r_wide = late_cnt(isqrt64(U / 2));

            vector<I> suff_w(ny, 0), suff_n(ny, 0);
            I sw = 0, sn = 0;
            for (int i = ny - 1; i >= 0; --i) {
                suff_w[i] = sw;
                suff_n[i] = sn;
                sw += cur_w[i];
                sn += cur_n[i];
            }

            if (!got_sample_fg && is_fg[idx]) {
                got_sample_fg = true;
                sample_t = t; sample_S = cur_S; sample_H = cur_H; sample_X = cur_X; sample_P = cur_P; sample_B = cur_B;
                sample_wide = suff_w;
                sample_near = suff_n;
            }

            for (int sc = 0; sc < 2; ++sc) {
                if (sc == 1 && !is_fg[idx]) continue;
                ScopeScan& Sc = scopes[sc];
                Sc.nblocks++;
                Sc.sum_S += cur_S; Sc.sum_H += cur_H; Sc.sum_X += cur_X;
                Sc.sum_P += cur_P; Sc.sum_B += cur_B;
                Sc.raw_late_sources += r_late;
                Sc.wide_only_sources += r_wide;
                for (int i = 0; i < ny; ++i) {
                    I cap_y = (I)((U128)U / sq_y[i]);
                    I trim_s = late_cnt(min<I>(isqrt64(U / 2), cap_y));
                    Sc.hs[i].add_block(t, cur_P, cur_X, suff_w[i], suff_n[i], trim_s);
                }
            }

            if (idx + 1 < nb_slice) {
                int out_i = idx;
                int in_i = idx + h;
                cur_S += so.w_S[in_i] - so.w_S[out_i];
                cur_H += so.w_H[in_i] - so.w_H[out_i];
                cur_X += so.w_X[in_i] - so.w_X[out_i];
                cur_P += so.w_P[in_i] - so.w_P[out_i];
                cur_B += so.w_B[in_i] - so.w_B[out_i];
                for (int k = 0; k < ny; ++k) {
                    cur_w[k] += so.w_wide[(size_t)in_i * ny + k] - so.w_wide[(size_t)out_i * ny + k];
                    cur_n[k] += so.w_near[(size_t)in_i * ny + k] - so.w_near[(size_t)out_i * ny + k];
                }
            }
        }

        for (int sc = 0; sc < 2; ++sc) {
            vector<array<I, 4>> d_sp(ny + 1, {0, 0, 0, 0});
            vector<array<I, 4>> d_cube(ny + 1, {0, 0, 0, 0});
            vector<array<I, 4>> d_noncube(ny + 1, {0, 0, 0, 0});
            vector<I> d_sqf(ny + 1, 0), d_nsqf(ny + 1, 0);

            for (const WideHit& wh : so.hits) {
                int il = max(0, wh.wi - h + 1);
                int ir = min(nb_slice - 1, wh.wi);
                int mult = 0;
                for (int idx = il; idx <= ir; ++idx) {
                    if (sc == 1 && !is_fg[idx]) continue;
                    ++mult;
                    I t = s_lo + idx;
                    U128 U_blk = (U128)((t + h) * (I)W - 1);
                    U128 p_u = (U128)wh.p;
                    int lo_m = 0, hi_m = wh.bucket;
                    while (lo_m < hi_m) {
                        int mid = (lo_m + hi_m) >> 1;
                        if (p_u * cube_y[mid] > U_blk) hi_m = mid;
                        else lo_m = mid + 1;
                    }
                    int m = lo_m;
                    if (m > 0) {
                        d_noncube[0][wh.species] += 1;
                        d_noncube[m][wh.species] -= 1;
                    }
                    if (m < wh.bucket) {
                        assert(wh.species == 0 || wh.species == 1);
                        total_cube_asserts += (wh.bucket - m);
                        d_cube[m][wh.species] += 1;
                        d_cube[wh.bucket][wh.species] -= 1;
                    }
                }
                if (mult > 0) {
                    d_sp[0][wh.species] += mult;
                    d_sp[wh.bucket][wh.species] -= mult;
                    if (wh.sqfree_x) { d_sqf[0] += mult; d_sqf[wh.bucket] -= mult; }
                    else { d_nsqf[0] += mult; d_nsqf[wh.bucket] -= mult; }
                }
            }

            array<I, 4> acc_sp = {0, 0, 0, 0}, acc_c = {0, 0, 0, 0}, acc_nc = {0, 0, 0, 0};
            I acc_sqf = 0, acc_nsqf = 0;
            for (int i = 0; i < ny; ++i) {
                acc_sqf += d_sqf[i]; acc_nsqf += d_nsqf[i];
                scopes[sc].hs[i].sqfree_x_spill += acc_sqf;
                scopes[sc].hs[i].nonsqfree_x_spill += acc_nsqf;
                for (int k = 0; k < 4; ++k) {
                    acc_sp[k] += d_sp[i][k];
                    acc_c[k] += d_cube[i][k];
                    acc_nc[k] += d_noncube[i][k];
                    scopes[sc].hs[i].sp[k] += acc_sp[k];
                    scopes[sc].hs[i].cube_sp[k] += acc_c[k];
                    scopes[sc].hs[i].noncube_sp[k] += acc_nc[k];
                }
            }
        }
    }

    for (int sc = 0; sc < 2; ++sc) {
        for (int i = 0; i < ny; ++i) {
            auto& hs = scopes[sc].hs[i];
            hs.finish_stream();
            I sp_tot = hs.sp[0] + hs.sp[1] + hs.sp[2] + hs.sp[3];
            assert(sp_tot == hs.spill_sum);
            assert(hs.sqfree_x_spill + hs.nonsqfree_x_spill == hs.spill_sum);
            for (int k = 0; k < 4; ++k) {
                assert(hs.cube_sp[k] + hs.noncube_sp[k] == hs.sp[k]);
            }
            assert(hs.cube_sp[2] == 0 && hs.cube_sp[3] == 0);
        }
    }

    cout << "META " << W << " " << h << " " << T << " " << z << " " << fresh << " "
         << grid.C << " " << grid.q << " " << total_op_hits << " " << total_cube_asserts << "\n";
    if (got_sample_fg) {
        cout << "SAMPLE_FG " << sample_t << " " << sample_S << " " << sample_H << " "
             << sample_X << " " << sample_P << " " << sample_B << "\n";
        for (int i = 0; i < ny; ++i) {
            cout << "SAMPLE_FG_Y " << heads[i] << " " << sample_wide[i] << " " << sample_near[i] << "\n";
        }
    }
    for (int sc = 0; sc < 2; ++sc) {
        const auto& Sc = scopes[sc];
        cout << "SCOPE " << sc << " " << Sc.nblocks << " " << Sc.sum_S << " " << Sc.sum_H << " "
             << Sc.sum_X << " " << Sc.sum_P << " " << Sc.sum_B << " "
             << Sc.raw_late_sources << " " << Sc.wide_only_sources << "\n";
        for (int i = 0; i < ny; ++i) {
            const auto& d = Sc.hs[i];
            cout << "HEAD " << sc << " " << heads[i] << " "
                 << d.spill_sum << " " << d.near_sum << " "
                 << d.sp[0] << " " << d.sp[1] << " " << d.sp[2] << " " << d.sp[3] << " "
                 << d.cube_sp[0] << " " << d.cube_sp[1] << " "
                 << d.noncube_sp[0] << " " << d.noncube_sp[1] << " "
                 << d.noncube_sp[2] << " " << d.noncube_sp[3] << " "
                 << d.sqfree_x_spill << " " << d.nonsqfree_x_spill << " "
                 << d.live_split << " " << d.no_X_split << " "
                 << d.min_margin_split << " " << d.min_margin_split_t << " "
                 << d.max_R_num << " " << d.max_R_den << " " << d.max_R_t << " "
                 << d.split_troughs << " "
                 << d.trough_min_margin << " " << d.trough_min_margin_t << " "
                 << d.trough_max_R_num << " " << d.trough_max_R_den << " " << d.trough_max_R_t << " "
                 << d.live_unsplit << " " << d.no_X_unsplit << " "
                 << d.min_margin_unsplit << " " << d.min_margin_unsplit_t << " "
                 << d.max_Runsplit_num << " " << d.max_Runsplit_den << " " << d.max_Runsplit_t << " "
                 << d.trimmed_sources_sum << "\n";
        }
    }
    return 0;
}

// ============================================================================
// SUBCOMMAND 2: profile_caps (Probe 2.2 — Dyadic p-profile + Transposed LPF + Discrete Upper Caps)
// ============================================================================
struct FullFactorSlot {
    I rem;
    uint32_t late1, late2;
    uint8_t nfac; // max <= 9 for all W >= 210 up to U <= 4e14
    uint8_t omega;
    uint8_t flags; // bit 1: is_sq
    uint32_t fp[10];
    uint8_t fe[10];
};

static inline I bonf_even(int deg, int r) {
    // bonfPoly(deg, r) = sum_{j=0}^{deg} (-1)^j * C(r, j), exact integer
    if (deg == 2) return 1 - r + (I)r * (r - 1) / 2;
    if (deg == 4) {
        I r2 = (I)r * (r - 1) / 2;
        I r3 = (I)r * (r - 1) * (r - 2) / 6;
        I r4 = (I)r * (r - 1) * (r - 2) * (r - 3) / 24;
        return 1 - r + r2 - r3 + r4;
    }
    return 1;
}

static inline int dyadic_p_band(int p, int z) {
    // Band k: (2^k * z, 2^{k+1} * z], k >= 0
    I lim = 2LL * z;
    int k = 0;
    while ((I)p > lim) {
        lim <<= 1;
        ++k;
    }
    return k;
}

// Exact integer ceil(S * num / den) via U128
static inline I ceil_scaled_rat(I num, I den, I S) {
    U128 a = (U128)num * (U128)S;
    return (I)((a + (U128)den - 1) / (U128)den);
}
static inline I floor_scaled_rat(I num, I den, I S) {
    return (I)(((U128)num * (U128)S) / (U128)den);
}

static inline I pronic_floor_val(I q) {
    I a = isqrt64(q);
    if (a * (a + 1) <= q) return a * (a + 1);
    return (a - 1) * a;
}

static inline I flexp_flog_val(I q) {
    I f = 1, k = 1;
    while (f <= q / (k + 1)) {
        ++k;
        f *= k;
    }
    return f;
}

static inline I pexp_plog_val(I q, const vector<int>& bank) {
    I pr = 1;
    for (int p : bank) {
        if (pr > q / p) break;
        pr *= p;
    }
    return pr;
}

// Compiled EXT-03 lower bound ext03Lo(n) = floor(log2 n)*(842/1215) + 3*(x^2 - 1)/(x^2 + 4x + 1), x = n / 2^k
// Returns exact scaled lower bound floor(S * ext03Lo(n)) with denominator S = 10^12 (so <= true ext03Lo(n))!
static inline I ext03_lo_scaled(I n, I S) {
    assert(n >= 2);
    int k = 63 - __builtin_clzll((unsigned long long)n);
    I pow2 = 1LL << k;
    // Let x = n / pow2. Then:
    // 3*(x^2 - 1)/(x^2 + 4x + 1) = 3*(n^2 - pow2^2) / (n^2 + 4*n*pow2 + pow2^2)
    U128 n2 = (U128)n * (U128)n;
    U128 p2 = (U128)pow2 * (U128)pow2;
    U128 pade_num = (U128)3 * (n2 - p2);
    U128 pade_den = n2 + (U128)4 * (U128)n * (U128)pow2 + p2;
    // Lower bound: floor(S * k * 842 / 1215) + floor(S * pade_num / pade_den)
    U128 t1 = ((U128)S * (U128)k * (U128)842) / (U128)1215;
    U128 t2 = ((U128)S * pade_num) / pade_den;
    return (I)(t1 + t2);
}

static int cmd_profile_caps(int argc, char** argv) {
    // args: profile_caps W h T z fresh head_csv verify_t
    assert(argc == 9);
    const int W = std::stoi(argv[2]);
    const int h = std::stoi(argv[3]);
    const I T = std::stoll(argv[4]);
    const int z = std::stoi(argv[5]);
    const I fresh = std::stoll(argv[6]);
    const vector<int> ys = parse_csv_ints(argv[7]);
    const I verify_t = std::stoll(argv[8]);
    const int ny = (int)ys.size();

    const I U_max = (T + h) * (I)W - 1;
    assert((U128)z * z * z <= (U128)U_max && (U128)U_max < (U128)(z + 1) * (z + 1) * (z + 1));
    const int sqrt_U = (int)isqrt64(U_max);

    vector<int> bank = build_prime_bank(sqrt_U);
    UnitGrid grid(W, bank);

    vector<std::pair<I, I>> slices;
    {
        I lo, hi;
        while (cin >> lo >> hi) {
            assert(lo >= 1 && lo <= hi && hi <= T);
            slices.push_back({lo, hi});
        }
    }

    // Number of dyadic p-bands covering (z, sqrt(U_max/2)]
    const int p_max_global = (int)isqrt64(U_max / 2);
    const int nbands = (p_max_global > z) ? (dyadic_p_band(p_max_global, z) + 1) : 1;

    // Precompute exact prime-based static tables up to p_max_global (scale S_H = 10^10, zero overflow)
    const I S_H = 10000000000LL; // 10^10

    // Collect primes in (z, p_max_global] and (base_p, z]
    vector<int> primes_late, primes_mid;
    for (int p : bank) {
        if (p > p_max_global) break;
        if (p > z) primes_late.push_back(p);
        else if (p >= grid.q) primes_mid.push_back(p);
    }

    // Dyadic bands for late primes p (same bands as p-profile!)
    struct BandHarm {
        int lo, hi, cnt;
        I H_ceil = 0, H_floor = 0;
        I H_pronic_ceil = 0;
        I H_flog_ceil = 0;
    };
    vector<BandHarm> p_bands(nbands);
    for (int k = 0; k < nbands; ++k) {
        p_bands[k].lo = (int)((1LL << k) * z);
        p_bands[k].hi = (int)min<I>((1LL << (k + 1)) * z, (I)p_max_global);
        p_bands[k].cnt = 0;
    }

    // Prefix sums over primes_late so per-block Cap5a/b/c use the block's exact p <= isqrt(U_blk/2)!
    const size_t n_late = primes_late.size();
    vector<I> pref_Hp_ceil(n_late + 1, 0), pref_Hp_pronic(n_late + 1, 0), pref_Hp_flog(n_late + 1, 0);
    for (size_t i = 0; i < n_late; ++i) {
        int p = primes_late[i];
        int k = dyadic_p_band(p, z);
        I hc = ceil_scaled_rat(1, p, S_H);
        I hf = floor_scaled_rat(1, p, S_H);
        I pr_den = pronic_floor_val(p);
        I fl_den = max(flexp_flog_val(p), pexp_plog_val(p, bank));
        I pr_best_den = max(pr_den, fl_den);
        I hpr = ceil_scaled_rat(1, pr_best_den, S_H);
        I hfl = ceil_scaled_rat(1, fl_den, S_H);
        p_bands[k].cnt++;
        p_bands[k].H_ceil += hc;
        p_bands[k].H_floor += hf;
        p_bands[k].H_pronic_ceil += hpr;
        p_bands[k].H_flog_ceil += hfl;
        pref_Hp_ceil[i + 1] = pref_Hp_ceil[i] + hc;
        pref_Hp_pronic[i + 1] = pref_Hp_pronic[i] + hpr;
        pref_Hp_flog[i + 1] = pref_Hp_flog[i] + hfl;
    }

    // Fine 1/4-octave sub-bands for p in (z, p_max_global] for exact per-block Cap6 EXT-03 Padé upper sum
    vector<std::pair<int, int>> p_sub;
    {
        int cur = z;
        while (cur < p_max_global) {
            int nxt = min(p_max_global, max(cur + 1, cur + cur / 4 + 1));
            p_sub.push_back({cur, nxt});
            cur = nxt;
        }
    }
    vector<I> p_sub_H(p_sub.size(), 0);
    {
        size_t psi = 0;
        for (int p : primes_late) {
            while (psi + 1 < p_sub.size() && p > p_sub[psi].second) ++psi;
            p_sub_H[psi] += ceil_scaled_rat(1, p, S_H);
        }
    }

    // Per-head Ha sums and fine a-sub-bands for exact per-block Cap6 EXT-03 Padé
    vector<I> Ha_ceil(ny, 0), Ha_pronic_ceil(ny, 0), Ha_flog_ceil(ny, 0);
    vector<vector<std::pair<int, int>>> a_subs(ny);
    vector<vector<I>> a_sub_Hs(ny);
    for (int yi = 0; yi < ny; ++yi) {
        int y = ys[yi];
        int cur = y;
        while (cur < z) {
            int nxt = min(z, max(cur + 1, cur + cur / 4 + 1));
            a_subs[yi].push_back({cur, nxt});
            cur = nxt;
        }
        a_sub_Hs[yi].assign(a_subs[yi].size(), 0);
        size_t asi = 0;
        for (int a : primes_mid) {
            if (a <= y) continue;
            I hc = ceil_scaled_rat(1, a, S_H);
            I pr_den = pronic_floor_val(a);
            I fl_den = max(flexp_flog_val(a), pexp_plog_val(a, bank));
            I pr_best_den = max(pr_den, fl_den);
            Ha_ceil[yi] += hc;
            Ha_pronic_ceil[yi] += ceil_scaled_rat(1, pr_best_den, S_H);
            Ha_flog_ceil[yi] += ceil_scaled_rat(1, fl_den, S_H);
            while (asi + 1 < a_subs[yi].size() && a > a_subs[yi][asi].second) ++asi;
            a_sub_Hs[yi][asi] += hc;
        }
    }

    // Per-(head, p-band) profile accumulators (fresh_gap)
    struct PBandAcc {
        I total = 0;
        I cube_om2 = 0;
        I noncube_om2 = 0;
        I noncube_om3p = 0;
    };
    vector<vector<PBandAcc>> pprof(ny, vector<PBandAcc>(nbands));

    // Per-head envelope trackers across all fresh_gap blocks
    struct EnvTrack {
        U128 sum_val = 0; // integer sum (or scaled by S_H if rational)
        I sound_all = 0;
        I sound_om2 = 0;
        I below_P = 0;
        I max_R_n = -1, max_R_d = 1;
        I min_tight_n = -1, min_tight_d = 1;
        void add_int(I cap, I P, I spill, I om2) {
            sum_val += (U128)cap;
            if (cap >= spill) ++sound_all;
            if (cap >= om2) ++sound_om2;
            if (cap < P) ++below_P;
            if (P > 0 && (max_R_n < 0 || ratio_gt(cap, P, max_R_n, max_R_d))) {
                max_R_n = cap; max_R_d = P;
            }
            if (spill > 0 && (min_tight_n < 0 || ratio_gt(min_tight_n, min_tight_d, cap, spill))) {
                min_tight_n = cap; min_tight_d = spill;
            }
        }
        void add_scaled(I cap_S, I S, I P, I spill, I om2) {
            sum_val += (U128)cap_S;
            if ((U128)cap_S >= (U128)spill * (U128)S) ++sound_all;
            if ((U128)cap_S >= (U128)om2 * (U128)S) ++sound_om2;
            if ((U128)cap_S < (U128)P * (U128)S) ++below_P;
            if (P > 0) {
                I den = P * S;
                if (max_R_n < 0 || ratio_gt(cap_S, den, max_R_n, max_R_d)) {
                    max_R_n = cap_S; max_R_d = den;
                }
            }
            if (spill > 0) {
                I den = spill * S;
                if (min_tight_n < 0 || ratio_gt(min_tight_n, min_tight_d, cap_S, den)) {
                    min_tight_n = cap_S; min_tight_d = den;
                }
            }
        }
    };

    const int NENV = 12;
    vector<array<EnvTrack, 12>> env(ny);
    I fg_blocks = 0;
    I fg_sum_P = 0;
    vector<I> fg_sum_spill(ny, 0), fg_sum_om2(ny, 0);
    I total_op_hits = 0;
    I total_m_shell_verified_blocks = 0;

    // Cache-friendly tile size (~350K-750K slots in L3 cache) + parallel across slices!
    const int tile_waves = (W >= 500000) ? 8 : max(h + 2, min(4096, max(16, 350000 / grid.C)));

    // Also store verification results on verify_t
    bool verified_target = false;
    I ver_P = 0;
    vector<I> ver_spill(ny, 0), ver_om2(ny, 0), ver_om2_transposed(ny, 0);
    vector<I> ver_cap1(ny, 0), ver_cap2(ny, 0), ver_cap3a(ny, 0), ver_cap3b(ny, 0), ver_cap3c(ny, 0), ver_cap4(ny, 0);

    struct PCSliceOut {
        I s_lo, s_hi;
        vector<int> w_P;
        vector<I> w_spill, w_om2, w_cap2, w_cap3a, w_cap3b, w_cap3c;
        struct PProfHit { int wi; int p; int lpf; uint8_t is_om2; };
        vector<PProfHit> p_hits;
        I op_hits = 0;
    };
    vector<PCSliceOut> pcsouts(slices.size());

    auto run_pc_slice = [&](size_t si) {
        auto [s_lo, s_hi] = slices[si];
        PCSliceOut& po = pcsouts[si];
        po.s_lo = s_lo;
        po.s_hi = s_hi;
        const I w_start = s_lo;
        const I w_end = s_hi + h;
        const int nw = (int)(w_end - w_start);
        po.w_P.assign(nw, 0);
        po.w_spill.assign((size_t)nw * ny, 0);
        po.w_om2.assign((size_t)nw * ny, 0);
        po.w_cap2.assign((size_t)nw * ny, 0);
        po.w_cap3a.assign((size_t)nw * ny, 0);
        po.w_cap3b.assign((size_t)nw * ny, 0);
        po.w_cap3c.assign((size_t)nw * ny, 0);

        vector<FullFactorSlot> fslots;
        for (I t0 = w_start; t0 < w_end; t0 += tile_waves) {
            I t1 = min(w_end, t0 + tile_waves);
            int cur_nw = (int)(t1 - t0);
            size_t nslots = (size_t)cur_nw * grid.C;
            fslots.resize(nslots);
            for (int dw = 0; dw < cur_nw; ++dw) {
                I bx = (t0 + dw) * (I)W;
                FullFactorSlot* row = fslots.data() + (size_t)dw * grid.C;
                for (int j = 0; j < grid.C; ++j) {
                    row[j].rem = bx + grid.unit[j];
                    row[j].late1 = 0; row[j].late2 = 0;
                    row[j].nfac = 0; row[j].omega = 0; row[j].flags = 2;
                }
            }
            I L = t0 * (I)W;
            I R = t1 * (I)W - 1;
            for (int p : bank) {
                if (p < grid.q) continue;
                if ((I)p * p > R) break;
                I u_lo = max<I>(p, (L - 1) / p + 1);
                I u_hi = R / p;
                if (u_lo > u_hi) continue;
                const bool is_late = (p > z);
                const I p_p2 = (I)p * (p + 2);
                I first = grid.position(u_lo);
                I last = grid.position(u_hi + 1);
                I offset = (first / grid.C) * (I)W;
                int j = (int)(first % grid.C);
                for (I i = first; i < last; ++i) {
                    I u = offset + grid.unit[j];
                    if (++j == grid.C) { j = 0; offset += W; }
                    I x = (I)p * u;
                    int dw = (int)(x / W - t0);
                    int r = (int)(x - (t0 + dw) * (I)W);
                    FullFactorSlot& s = fslots[(size_t)dw * grid.C + grid.rank[(size_t)r]];
                    uint8_t e = 0;
                    do { s.rem /= p; ++e; } while (pulse(p, s.rem));
                    assert(s.nfac < 10);
                    s.fp[s.nfac] = (uint32_t)p;
                    s.fe[s.nfac] = e;
                    s.nfac++;
                    s.omega = (uint8_t)(s.omega + e);
                    if (e & 1) s.flags &= (uint8_t)~2;
                    if (is_late && x >= p_p2) {
                        if (s.late1 == 0) s.late1 = (uint32_t)p;
                        else { assert(s.late2 == 0); s.late2 = (uint32_t)p; }
                    }
                    ++po.op_hits;
                }
            }

            for (int dw = 0; dw < cur_nw; ++dw) {
                int wi = (int)((t0 + dw) - w_start);
                FullFactorSlot* row = fslots.data() + (size_t)dw * grid.C;
                int P_cnt = 0;
                for (int j = 0; j < grid.C; ++j) {
                    FullFactorSlot& s = row[j];
                    if (s.rem > 1) {
                        s.omega++;
                        s.flags &= (uint8_t)~2;
                    }
                    if (!(s.flags & 2) && s.omega == 1) ++P_cnt;
                    if (s.late1 == 0) continue;
                    I x = (t0 + dw) * (I)W + grid.unit[j];
                    uint32_t lates[2] = {s.late1, s.late2};
                    int lpf_x = (s.nfac > 0) ? (int)s.fp[0] : (int)min<I>(s.rem, (I)std::numeric_limits<int>::max());
                    for (int li = 0; li < 2; ++li) {
                        int p = (int)lates[li];
                        if (!p) break;
                        I u = x / p;
                        if (s.omega < 3 || u < 2LL * p) continue;
                        if (lpf_x > ys[0]) {
                            po.p_hits.push_back({wi, p, lpf_x, (uint8_t)(s.omega == 3 ? 1 : 0)});
                        }
                        for (int yi = 0; yi < ny; ++yi) {
                            int y = ys[yi];
                            size_t off = (size_t)wi * ny + yi;
                            if (lpf_x > y) {
                                po.w_spill[off]++;
                                if (s.omega == 3) po.w_om2[off]++;
                            }
                            for (int fi = 0; fi < s.nfac; ++fi) {
                                int a = (int)s.fp[fi];
                                if (a <= y) continue;
                                if ((I)a * a > u) break;
                                if (a == p && s.fe[fi] == 1) continue;
                                po.w_cap2[off]++;
                                int r_cnt = 0;
                                for (int gi = 0; gi < s.nfac; ++gi) {
                                    int rp = (int)s.fp[gi];
                                    if (rp > y) break;
                                    int rem_e = (int)s.fe[gi] - (rp == p ? 1 : 0) - (rp == a ? 1 : 0);
                                    if (rem_e > 0) ++r_cnt;
                                }
                                if (r_cnt == 0) po.w_cap3a[off]++;
                                po.w_cap3b[off] += bonf_even(2, r_cnt);
                                po.w_cap3c[off] += bonf_even(4, r_cnt);
                            }
                        }
                    }
                }
                po.w_P[wi] = P_cnt;
            }
        }
    };

    {
        int nt = (W >= 30030 && slices.size() > 1) ? min(4, (int)slices.size()) : 1;
        if (nt == 1) {
            for (size_t si = 0; si < slices.size(); ++si) run_pc_slice(si);
        } else {
            vector<std::thread> ths;
            for (int tid = 0; tid < nt; ++tid) {
                ths.emplace_back([&, tid, nt]() {
                    for (size_t si = (size_t)tid; si < slices.size(); si += (size_t)nt) run_pc_slice(si);
                });
            }
            for (auto& th : ths) th.join();
        }
    }

    for (size_t si = 0; si < slices.size(); ++si) {
        const PCSliceOut& po = pcsouts[si];
        total_op_hits += po.op_hits;
        const I s_lo = po.s_lo, s_hi = po.s_hi;
        const int nb_slice = (int)(s_hi - s_lo + 1);

        vector<uint8_t> is_fg(nb_slice, 0);
        I root = isqrt64(s_lo * (I)W - 1);
        for (int idx = 0; idx < nb_slice; ++idx) {
            I t = s_lo + idx;
            I L = t * (I)W, U = (t + h) * (I)W - 1;
            while ((U128)(root + 1) * (U128)(root + 1) < (U128)L) ++root;
            bool gap = (U128)(root + 1) * (U128)(root + 1) > (U128)U;
            if (gap && t >= fresh) is_fg[idx] = 1;
        }

        // Accumulate p-profile for fresh_gap blocks
        for (const auto& ph : po.p_hits) {
            int il = max(0, ph.wi - h + 1);
            int ir = min(nb_slice - 1, ph.wi);
            int kb = dyadic_p_band(ph.p, z);
            for (int idx = il; idx <= ir; ++idx) {
                if (!is_fg[idx]) continue;
                U128 U_blk = (U128)((s_lo + idx + h) * (I)W - 1);
                for (int yi = 0; yi < ny; ++yi) {
                    if (ph.lpf <= ys[yi]) break;
                    U128 y1 = (U128)(ys[yi] + 1);
                    bool is_cube = (U128)ph.p * y1 * y1 * y1 > U_blk;
                    auto& acc = pprof[yi][kb];
                    acc.total++;
                    if (is_cube) {
                        assert(ph.is_om2 == 1);
                        acc.cube_om2++;
                    } else if (ph.is_om2) {
                        acc.noncube_om2++;
                    } else {
                        acc.noncube_om3p++;
                    }
                }
            }
        }

        // Sliding window over fresh_gap blocks in this slice
        for (int idx = 0; idx < nb_slice; ++idx) {
            if (!is_fg[idx]) continue;
            I t = s_lo + idx;
            I L = t * (I)W;
            I U = (t + h) * (I)W - 1;
            ++fg_blocks;
            I P_blk = 0;
            for (int d = 0; d < h; ++d) P_blk += po.w_P[idx + d];
            fg_sum_P += P_blk;

            vector<I> blk_cap1(ny, 0), blk_cap4(ny, 0);
            I p_lim_half = isqrt64(U / 2);
            I pi_z_val = pi_bank(bank, z);
            I hC = h * (I)grid.C;
            for (int a : primes_mid) {
                if (a <= ys[0]) continue;
                I m_lo = (L + a - 1) / a;
                I m_hi = U / a;
                I unit_m = (m_lo <= m_hi) ? (grid.position(m_hi + 1) - grid.position(m_lo)) : 0;
                I p_top = min<I>(p_lim_half, U / ((I)a * a));
                I c1_a = 0;
                if (p_top > z) {
                    if ((I)(z + 1) * a >= hC) {
                        c1_a = pi_bank(bank, p_top) - pi_z_val;
                    } else {
                        for (int p : primes_late) {
                            if (p > p_top) break;
                            c1_a += (hC + (I)p * a - 1) / ((I)p * a);
                        }
                    }
                }
                for (int yi = 0; yi < ny; ++yi) {
                    if (a > ys[yi]) {
                        blk_cap4[yi] += unit_m;
                        blk_cap1[yi] += c1_a;
                    } else break;
                }
            }

            size_t late_cnt_blk = (size_t)(std::upper_bound(primes_late.begin(), primes_late.end(), (int)p_lim_half) - primes_late.begin());
            I hp_c_blk = pref_Hp_ceil[late_cnt_blk];
            I hp_pr_blk = pref_Hp_pronic[late_cnt_blk];
            I hp_fl_blk = pref_Hp_flog[late_cnt_blk];

            for (int yi = 0; yi < ny; ++yi) {
                I sp = 0, om2 = 0, c2 = 0, c3a = 0, c3b = 0, c3c = 0;
                for (int d = 0; d < h; ++d) {
                    size_t off = (size_t)(idx + d) * ny + yi;
                    sp += po.w_spill[off];
                    om2 += po.w_om2[off];
                    c2 += po.w_cap2[off];
                    c3a += po.w_cap3a[off];
                    c3b += po.w_cap3b[off];
                    c3c += po.w_cap3c[off];
                }
                fg_sum_spill[yi] += sp;
                fg_sum_om2[yi] += om2;
                assert(c2 >= c3a && c3a >= sp && c3b >= c3a && c3c >= c3a);
                assert(2 * blk_cap4[yi] >= sp);
                assert(blk_cap1[yi] >= om2);

                I c5a_S = (I)(((U128)hC * (U128)hp_c_blk * (U128)Ha_ceil[yi] + (U128)S_H - 1) / (U128)S_H);
                I c5b_S = (I)(((U128)hC * (U128)hp_pr_blk * (U128)Ha_pronic_ceil[yi] + (U128)S_H - 1) / (U128)S_H);
                I c5c_S = (I)(((U128)hC * (U128)hp_fl_blk * (U128)Ha_flog_ceil[yi] + (U128)S_H - 1) / (U128)S_H);

                // Per-block Cap6 EXT-03 Padé upper density sum using exact block L, U and p <= isqrt(U/2)
                I c6_S = 0;
                const auto& a_sub = a_subs[yi];
                const auto& a_sub_H = a_sub_Hs[yi];
                for (size_t ai = 0; ai < a_sub.size(); ++ai) {
                    if (a_sub_H[ai] == 0) continue;
                    I a_lo1 = a_sub[ai].first + 1;
                    I a_hi = a_sub[ai].second;
                    if ((U128)(z + 1) * (U128)a_lo1 * (U128)a_lo1 > (U128)U) break;
                    for (size_t pi = 0; pi < p_sub.size(); ++pi) {
                        if (p_sub_H[pi] == 0) continue;
                        I p_lo1 = p_sub[pi].first + 1;
                        I p_hi = min<I>((I)p_sub[pi].second, p_lim_half);
                        if (p_lo1 > p_lim_half) break;
                        if ((U128)p_lo1 * (U128)a_lo1 * (U128)a_lo1 > (U128)U) break;
                        I b_min = max<I>(a_lo1, (I)((U128)L / ((U128)p_hi * (U128)a_hi)));
                        if (b_min < 2) b_min = 2;
                        I ln_lo_S = ext03_lo_scaled(b_min, S_H);
                        U128 num = (U128)(h * (I)W) * (U128)a_sub_H[ai] * (U128)p_sub_H[pi];
                        c6_S += (I)((num + (U128)ln_lo_S - 1) / (U128)ln_lo_S);
                    }
                }

                env[yi][0].add_int(blk_cap1[yi], P_blk, sp, om2);
                env[yi][1].add_int(c2, P_blk, sp, om2);
                env[yi][2].add_int(c3a, P_blk, sp, om2);
                env[yi][3].add_int(c3b, P_blk, sp, om2);
                env[yi][4].add_int(c3c, P_blk, sp, om2);
                env[yi][5].add_int(blk_cap4[yi], P_blk, sp, om2);
                env[yi][6].add_int(2 * blk_cap4[yi], P_blk, sp, om2);
                env[yi][7].add_scaled(c5a_S, S_H, P_blk, sp, om2);
                env[yi][8].add_scaled(c5b_S, S_H, P_blk, sp, om2);
                env[yi][9].add_scaled(c5c_S, S_H, P_blk, sp, om2);
                env[yi][10].add_scaled(c6_S, S_H, P_blk, sp, om2);
                env[yi][11].add_scaled(2 * c6_S, S_H, P_blk, sp, om2);

                if (t == verify_t) {
                    ver_P = P_blk;
                    ver_spill[yi] = sp;
                    ver_om2[yi] = om2;
                    ver_cap1[yi] = blk_cap1[yi];
                    ver_cap2[yi] = c2;
                    ver_cap3a[yi] = c3a;
                    ver_cap3b[yi] = c3b;
                    ver_cap3c[yi] = c3c;
                    ver_cap4[yi] = blk_cap4[yi];
                }
            }
            if (t == verify_t) verified_target = true;
        }
    }

    // Independent literal transposed #013/#088 (a, p) -> b prime double-sum verification on verify_t!
    // Uses direct prime bank + primality bitset up to U_ver / ((z+1) * (ys[0]+1)) with ZERO reading from fslots!
    assert(verified_target);
    {
        I L = verify_t * (I)W;
        I U = (verify_t + h) * (I)W - 1;
        I span_W = (I)h * (I)W;
        I max_b_needed = U / ((I)(z + 1) * (I)(ys[0] + 1));
        int b_lim = (int)max<I>(max_b_needed, (I)sqrt_U);
        vector<int> b_primes = (b_lim <= sqrt_U) ? bank : build_prime_bank(b_lim);
        vector<uint8_t> is_pr((size_t)(b_lim + 1), 0);
        for (int bp : b_primes) is_pr[(size_t)bp] = 1;

        I p_lim_half = isqrt64(U / 2);
        vector<int> active_as;
        for (int a : primes_mid) {
            if (a <= ys[0]) continue;
            I p_top = min<I>(p_lim_half, U / ((I)a * a));
            if (p_top <= z) break;
            active_as.push_back(a);
        }

        const int nt = (active_as.size() >= 64) ? 4 : 1;
        vector<vector<I>> partial(nt, vector<I>(ny, 0));
        auto worker = [&](int tid) {
            for (size_t ai = (size_t)tid; ai < active_as.size(); ai += (size_t)nt) {
                int a = active_as[ai];
                I p_top = min<I>(p_lim_half, U / ((I)a * a));
                I cnt_a = 0;
                for (int p : primes_late) {
                    if (p > p_top) break;
                    I pa = (I)p * (I)a;
                    I b_hi = U / pa;
                    I rem = U - b_hi * pa;
                    if (rem >= span_W) continue;
                    if (pa >= span_W) {
                        // Unique integer candidate b = b_hi in [ceil(L/pa), floor(U/pa)]
                        if (b_hi >= a && (I)a * b_hi >= 2LL * p && is_pr[(size_t)b_hi]) ++cnt_a;
                    } else {
                        I b_lo = max<I>(a, max<I>((2LL * p + a - 1) / a, (L + pa - 1) / pa));
                        for (I b = b_lo; b <= b_hi; ++b) {
                            if (is_pr[(size_t)b]) ++cnt_a;
                        }
                    }
                }
                for (int yi = 0; yi < ny; ++yi) {
                    if (a > ys[yi]) partial[tid][yi] += cnt_a;
                    else break;
                }
            }
        };
        if (nt == 1) {
            worker(0);
        } else {
            vector<std::thread> ths;
            for (int tid = 0; tid < nt; ++tid) ths.emplace_back(worker, tid);
            for (auto& th : ths) th.join();
        }
        for (int tid = 0; tid < nt; ++tid) {
            for (int yi = 0; yi < ny; ++yi) ver_om2_transposed[yi] += partial[tid][yi];
        }
        for (int yi = 0; yi < ny; ++yi) {
            assert(ver_om2_transposed[yi] == ver_om2[yi]);
        }
        total_m_shell_verified_blocks = 1;
    }

    cout << "PC_META " << W << " " << h << " " << T << " " << z << " " << grid.C << " "
         << fg_blocks << " " << fg_sum_P << " " << nbands << " " << total_op_hits << " "
         << total_m_shell_verified_blocks << " " << S_H << "\n";
    for (int k = 0; k < nbands; ++k) {
        cout << "PBAND_META " << k << " " << p_bands[k].lo << " " << p_bands[k].hi << " "
             << p_bands[k].cnt << " " << p_bands[k].H_ceil << " " << p_bands[k].H_floor << "\n";
    }
    const char* env_names[12] = {
        "Cap1_PerPair_ActiveWheelCeil",
        "Cap2_Exact_UnitB",
        "Cap3a_GEM07c_YRoughB",
        "Cap3b_GEM07c_Bonf2",
        "Cap3c_GEM07c_Bonf4",
        "Cap4_AShell_WheelCount",
        "Cap4x2_AShell_Uncond",
        "Cap5a_ExactHarmonic_WheelQ",
        "Cap5b_PronicHarmonic_WheelQ",
        "Cap5c_FLogCurves_HarmonicUpper_WheelQ",
        "Cap6_EXT03_Pade_Density_Q",
        "Cap6x2_EXT03_Pade_2x_Q"
    };
    const int env_is_scaled[12] = {0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1};
    for (int yi = 0; yi < ny; ++yi) {
        int y = ys[yi];
        cout << "PC_HEAD " << y << " " << fg_sum_spill[yi] << " " << fg_sum_om2[yi] << " "
             << verify_t << " " << ver_P << " " << ver_spill[yi] << " " << ver_om2[yi] << " "
             << ver_om2_transposed[yi] << " " << ver_cap1[yi] << " " << ver_cap2[yi] << " "
             << ver_cap3a[yi] << " " << ver_cap3b[yi] << " " << ver_cap3c[yi] << " " << ver_cap4[yi] << "\n";
        for (int k = 0; k < nbands; ++k) {
            const auto& pb = pprof[yi][k];
            cout << "PBAND " << y << " " << k << " " << pb.total << " " << pb.cube_om2 << " "
                 << pb.noncube_om2 << " " << pb.noncube_om3p << "\n";
        }
        for (int ei = 0; ei < NENV; ++ei) {
            const auto& e = env[yi][ei];
            cout << "ENV " << y << " " << env_names[ei] << " " << env_is_scaled[ei] << " "
                 << u128_to_str(e.sum_val) << " " << e.sound_all << " " << e.sound_om2 << " " << e.below_P << " "
                 << e.max_R_n << " " << e.max_R_d << " " << e.min_tight_n << " " << e.min_tight_d << "\n";
        }
    }
    return 0;
}

// ============================================================================
// SUBCOMMAND 3: shell (Probe 2.3 — High Square Shells under y = floor(sqrt(2z)) + Survey 1 overlap)
// ============================================================================
struct LeakEvent6 {
    int w6;
    uint16_t bucket;
    uint8_t is_near;
};

static int cmd_shell(int argc, char** argv) {
    // args: shell N head_csv
    assert(argc == 4);
    const I N = std::stoll(argv[2]);
    const vector<int> req_heads = parse_csv_ints(argv[3]);

    const I L_shell = N * N + 1;
    const I U_shell = (N + 1) * (N + 1) - 1;
    const int z = (int)icbrt64(U_shell);
    const int sqrt_U = (int)N;

    vector<int> bank = build_prime_bank(sqrt_U);

    vector<int> levels;
    vector<int> level_base_p;
    {
        I w = 1;
        for (int p : bank) {
            if (w > N / p) break;
            w *= p;
            if (w >= 6) {
                levels.push_back((int)w);
                level_base_p.push_back(p);
            }
        }
    }
    assert(!levels.empty());

    vector<int> heads;
    heads.push_back(3);
    for (int y : req_heads) {
        if (y >= 3 && y <= z) heads.push_back(y);
    }
    heads.push_back(z);
    std::sort(heads.begin(), heads.end());
    heads.erase(std::unique(heads.begin(), heads.end()), heads.end());
    const int ny = (int)heads.size();

    vector<uint16_t> bucket(z + 1, 0);
    for (int p : bank) {
        if (p < 5) continue;
        if (p > z) break;
        int idx = (int)(std::lower_bound(heads.begin(), heads.end(), p) - heads.begin());
        assert(idx > 0 && idx < ny);
        bucket[p] = (uint16_t)idx;
    }

    const I base6 = (N * N) / 6 + 1;
    const I stop6 = ((N + 1) * (N + 1)) / 6;
    const int nw6 = (int)(stop6 - base6);
    assert(nw6 > 0);

    vector<uint8_t> P6(nw6, 0);
    vector<LeakEvent6> events;
    events.reserve((size_t)nw6);
    I total_op_hits = 0;
    I total_P1 = 0;

    const int TILE6 = 500000;
    vector<Slot> slots;
    for (int off = 0; off < nw6; off += TILE6) {
        int cur_nw = min(TILE6, nw6 - off);
        I t0 = base6 + off;
        I t1 = t0 + cur_nw;
        slots.resize((size_t)cur_nw * 2);
        for (int dw = 0; dw < cur_nw; ++dw) {
            I bx = (t0 + dw) * 6;
            slots[(size_t)dw * 2]     = {bx + 1, 0, 0, 0, 0, 0, 3};
            slots[(size_t)dw * 2 + 1] = {bx + 5, 0, 0, 0, 0, 0, 3};
        }
        I L = t0 * 6;
        I R = t1 * 6 - 1;
        auto pos6 = [](I u) -> I {
            I q6 = u / 6, r6 = u % 6;
            return q6 * 2 + (r6 > 1 ? 1 : 0) + (r6 > 5 ? 1 : 0);
        };
        for (int p : bank) {
            if (p < 5) continue;
            if ((I)p * p > R) break;
            I u_lo = max<I>(p, (L - 1) / p + 1);
            I u_hi = R / p;
            if (u_lo > u_hi) continue;
            I first = pos6(u_lo);
            I last = pos6(u_hi + 1);
            const bool is_early = (p <= z);
            const I p_p2 = (I)p * (p + 2);
            for (I i = first; i < last; ++i) {
                I u = (i >> 1) * 6 + ((i & 1) ? 5 : 1);
                I x = (I)p * u;
                int dw = (int)(x / 6 - t0);
                int r = (int)(x - (t0 + dw) * 6);
                Slot& s = slots[(size_t)dw * 2 + (r == 5 ? 1 : 0)];
                if (s.lpf == 0) s.lpf = (uint32_t)p;
                uint8_t e = 0;
                do { s.rem /= p; ++e; } while (pulse(p, s.rem));
                s.omega = (uint8_t)(s.omega + e);
                if (e >= 2) s.flags &= (uint8_t)~1;
                if (e & 1) s.flags &= (uint8_t)~2;
                if (is_early) {
                    s.early_cnt++;
                } else {
                    assert(e <= 2);
                    if (x >= p_p2) {
                        if (s.late1 == 0) s.late1 = (uint32_t)p;
                        else { assert(s.late2 == 0 && e == 1); s.late2 = (uint32_t)p; }
                    }
                }
                ++total_op_hits;
            }
        }
        for (int dw = 0; dw < cur_nw; ++dw) {
            int w_idx = off + dw;
            int S = 0, H = 0, X = 0, P = 0, B = 0;
            for (int j = 0; j < 2; ++j) {
                Slot& s = slots[(size_t)dw * 2 + j];
                if (s.rem > 1) {
                    if (s.lpf == 0) s.lpf = (uint32_t)min<I>(s.rem, (I)std::numeric_limits<uint32_t>::max());
                    s.omega++;
                    s.flags &= (uint8_t)~2;
                }
                assert((s.flags & 2) == 0);
                ++S;
                H += s.early_cnt;
                if (s.early_cnt > 1) X += (s.early_cnt - 1);
                if (s.omega == 1) ++P;
                I x = (t0 + dw) * 6 + (j ? 5 : 1);
                const uint32_t lates[2] = {s.late1, s.late2};
                for (int li = 0; li < 2; ++li) {
                    int p = (int)lates[li];
                    if (!p) break;
                    I u = x / p;
                    if (s.omega == 2) ++B;
                    else {
                        assert(s.omega >= 3 && s.lpf >= 5 && s.lpf <= (uint32_t)z);
                        events.push_back({w_idx, bucket[s.lpf], (uint8_t)(u < 2LL * p ? 1 : 0)});
                    }
                }
            }
            assert(P + H + B == S + X);
            P6[w_idx] = (uint8_t)P;
            total_P1 += P;
        }
    }

    cout << "SHELL_META " << N << " " << L_shell << " " << U_shell << " " << z << " "
         << nw6 << " " << total_P1 << " " << total_op_hits << " " << levels.size() << "\n";

    // Detailed evaluation on the top 3 active rulers (covers W_top, W_pred, and W_6=30030 even when W_8=9699690 active)
    for (size_t li = 0; li < levels.size(); ++li) {
        if (li + 3 < levels.size()) continue;
        const int W = levels[li];
        const int bp = level_base_p[li];
        const int j = W / 6;
        const I t_start = (N * N) / W + 1;
        const I t_end = ((N + 1) * (N + 1)) / W;
        const int H_mark = (int)(t_end - t_start);
        assert(H_mark >= 1);
        const int a6 = (int)(t_start * j - base6);
        const int b6 = (int)(t_end * j - base6);

        vector<int> pP(H_mark + 1, 0);
        for (int wi = 0; wi < H_mark; ++wi) {
            int sum_p = 0;
            for (int k = 0; k < j; ++k) sum_p += P6[a6 + wi * j + k];
            pP[wi + 1] = pP[wi] + sum_p;
        }

        int first_hi = 0;
        while (first_hi < ny && heads[first_hi] < bp) ++first_hi;

        vector<int> wb((size_t)H_mark * ny, 0);
        vector<int> nb((size_t)H_mark * ny, 0);
        for (const auto& ev : events) {
            if (ev.w6 < a6 || ev.w6 >= b6) continue;
            int wi = (ev.w6 - a6) / j;
            if (ev.is_near) nb[(size_t)wi * ny + ev.bucket] += 1;
            else wb[(size_t)wi * ny + ev.bucket] += 1;
        }
        vector<int> pWide((size_t)(H_mark + 1) * ny, 0);
        vector<int> pNear((size_t)(H_mark + 1) * ny, 0);
        for (int wi = 0; wi < H_mark; ++wi) {
            int sw = 0, sn = 0;
            for (int i = ny - 1; i >= 0; --i) {
                pWide[(size_t)(wi + 1) * ny + i] = pWide[(size_t)wi * ny + i] + sw;
                pNear[(size_t)(wi + 1) * ny + i] = pNear[(size_t)wi * ny + i] + sn;
                sw += wb[(size_t)wi * ny + i];
                sn += nb[(size_t)wi * ny + i];
            }
        }

        vector<int> test_hs;
        for (int ch : {1, 2, 3, 4, 8, 16, 32, 64, 128, H_mark}) {
            if (ch >= 1 && ch <= H_mark && std::find(test_hs.begin(), test_hs.end(), ch) == test_hs.end()) {
                test_hs.push_back(ch);
            }
        }
        std::sort(test_hs.begin(), test_hs.end());

        for (int h : test_hs) {
            int blocks = H_mark - h + 1;
            cout << "LVL_H " << W << " " << t_start << " " << H_mark << " " << h << " " << blocks << "\n";
            for (int i = first_hi; i < ny; ++i) {
                I sum_P_blk = 0, sum_W_blk = 0, sum_N_blk = 0;
                I min_m = (1LL << 60), min_m_un = (1LL << 60);
                I max_R_n = -1, max_R_d = 1, min_R_n = -1, min_R_d = 1;
                int live_s = 0, live_u = 0;
                for (int u = 0; u < blocks; ++u) {
                    I P_blk = pP[u + h] - pP[u];
                    I W_blk = pWide[(size_t)(u + h) * ny + i] - pWide[(size_t)u * ny + i];
                    I N_blk = pNear[(size_t)(u + h) * ny + i] - pNear[(size_t)u * ny + i];
                    sum_P_blk += P_blk;
                    sum_W_blk += W_blk;
                    sum_N_blk += N_blk;
                    I m = P_blk - W_blk;
                    I mu = P_blk - (W_blk + N_blk);
                    if (m < min_m) min_m = m;
                    if (mu < min_m_un) min_m_un = mu;
                    if (W_blk < P_blk) ++live_s;
                    if (W_blk + N_blk < P_blk) ++live_u;
                    if (max_R_n < 0 || ratio_gt(W_blk, P_blk, max_R_n, max_R_d)) { max_R_n = W_blk; max_R_d = P_blk; }
                    if (min_R_n < 0 || ratio_gt(min_R_n, min_R_d, W_blk, P_blk)) { min_R_n = W_blk; min_R_d = P_blk; }
                }
                cout << "LVL_Y " << W << " " << h << " " << heads[i] << " "
                     << sum_P_blk << " " << sum_W_blk << " " << sum_N_blk << " "
                     << live_s << " " << live_u << " " << min_m << " " << min_m_un << " "
                     << max_R_n << " " << max_R_d << " " << min_R_n << " " << min_R_d << "\n";
            }
        }
    }
    return 0;
}

// ============================================================================
// SUBCOMMAND 4: slice_heights (Probe 2.3 — Vertical h-sweep on W=510,510 slices)
// ============================================================================
static int cmd_slice_heights(int argc, char** argv) {
    // args: slice_heights W T z fresh head_csv
    assert(argc == 7);
    const int W = std::stoi(argv[2]);
    const I T = std::stoll(argv[3]);
    const int z = std::stoi(argv[4]);
    const I fresh = std::stoll(argv[5]);
    const vector<int> req_heads = parse_csv_ints(argv[6]);

    vector<std::pair<I, int>> slices; // (start_wave, nw_waves)
    {
        I s0;
        int nw;
        while (cin >> s0 >> nw) {
            assert(s0 >= 1 && nw >= 2);
            slices.push_back({s0, nw});
        }
    }
    I max_end = 0;
    for (auto [s0, nw] : slices) max_end = max(max_end, s0 + nw);
    const I U_max = max_end * (I)W - 1;
    assert((U128)U_max < (U128)(z + 1) * (z + 1) * (z + 1));
    const int sqrt_U = (int)isqrt64(U_max);

    vector<int> bank = build_prime_bank(sqrt_U);
    UnitGrid grid(W, bank);

    vector<int> heads;
    heads.push_back(grid.base_p);
    for (int y : req_heads) {
        if (y >= grid.base_p && y <= z) heads.push_back(y);
    }
    heads.push_back(z);
    std::sort(heads.begin(), heads.end());
    heads.erase(std::unique(heads.begin(), heads.end()), heads.end());
    const int ny = (int)heads.size();

    vector<uint16_t> bucket(z + 1, 0);
    for (int p : bank) {
        if (p < grid.q) continue;
        if (p > z) break;
        int idx = (int)(std::lower_bound(heads.begin(), heads.end(), p) - heads.begin());
        assert(idx > 0 && idx < ny);
        bucket[p] = (uint16_t)idx;
    }

    const int hs[8] = {1, 2, 3, 4, 8, 16, 32, 64};
    struct HScopeAcc {
        I blocks = 0;
        I sum_P = 0;
        vector<I> sum_W, sum_N, live_s, live_u, min_m, max_Rn, max_Rd;
        explicit HScopeAcc(int ny_)
            : sum_W(ny_, 0), sum_N(ny_, 0), live_s(ny_, 0), live_u(ny_, 0),
              min_m(ny_, 1LL << 60), max_Rn(ny_, -1), max_Rd(ny_, 1) {}
    };
    // acc[sc][hi]: sc=0 all, sc=1 fresh_gap
    vector<vector<HScopeAcc>> acc(2, vector<HScopeAcc>(8, HScopeAcc(ny)));
    I total_op_hits = 0;
    const int tile_waves = 8;

    struct SHSliceOut {
        I s0;
        int nw;
        vector<int> pP, pW, pN;
        I op_hits = 0;
    };
    vector<SHSliceOut> shouts(slices.size());
    auto run_sh_slice = [&](size_t si) {
        auto [s0, nw] = slices[si];
        SHSliceOut& so = shouts[si];
        so.s0 = s0; so.nw = nw;
        so.pP.assign(nw + 1, 0);
        so.pW.assign((size_t)(nw + 1) * ny, 0);
        so.pN.assign((size_t)(nw + 1) * ny, 0);
        vector<Slot> slots;
        for (int off = 0; off < nw; off += tile_waves) {
            int cur_nw = min(tile_waves, nw - off);
            grid.factor_tile(s0 + off, s0 + off + cur_nw, z, bank, slots, so.op_hits);
            for (int dw = 0; dw < cur_nw; ++dw) {
                int wi = off + dw;
                const Slot* row = slots.data() + (size_t)dw * grid.C;
                int P = 0;
                vector<int> wb(ny, 0), nb(ny, 0);
                for (int j = 0; j < grid.C; ++j) {
                    const Slot& s = row[j];
                    if (!(s.flags & 2) && s.omega == 1) ++P;
                    I x = (s0 + wi) * (I)W + grid.unit[j];
                    uint32_t lates[2] = {s.late1, s.late2};
                    for (int li = 0; li < 2; ++li) {
                        int p = (int)lates[li];
                        if (!p) break;
                        I u = x / p;
                        if (s.omega >= 3) {
                            uint16_t b = bucket[s.lpf];
                            if (u < 2LL * p) nb[b]++;
                            else wb[b]++;
                        }
                    }
                }
                so.pP[wi + 1] = so.pP[wi] + P;
                int sw = 0, sn = 0;
                for (int i = ny - 1; i >= 0; --i) {
                    so.pW[(size_t)(wi + 1) * ny + i] = so.pW[(size_t)wi * ny + i] + sw;
                    so.pN[(size_t)(wi + 1) * ny + i] = so.pN[(size_t)wi * ny + i] + sn;
                    sw += wb[i];
                    sn += nb[i];
                }
            }
        }
    };

    {
        int nt = min(4, (int)slices.size());
        vector<std::thread> ths;
        for (int tid = 0; tid < nt; ++tid) {
            ths.emplace_back([&, tid, nt]() {
                for (size_t si = (size_t)tid; si < slices.size(); si += (size_t)nt) run_sh_slice(si);
            });
        }
        for (auto& th : ths) th.join();
    }

    for (size_t si = 0; si < slices.size(); ++si) {
        const SHSliceOut& so = shouts[si];
        total_op_hits += so.op_hits;
        I s0 = so.s0;
        int nw = so.nw;
        const auto& pP = so.pP;
        const auto& pW = so.pW;
        const auto& pN = so.pN;

        for (int hi = 0; hi < 8; ++hi) {
            int h = hs[hi];
            if (nw < h) continue;
            // For h == 2, match Survey 1's exact 48 starts if nw >= 49 (u in [0, min(nw - h, 47)])?
            // Wait: use all nw - h + 1 blocks for uniform height envelope; for h=2 parity, Scan already checks exact [a, a+47]!
            int nblks = nw - h + 1;
            I root = isqrt64(s0 * (I)W - 1);
            for (int u = 0; u < nblks; ++u) {
                I t = s0 + u;
                if (t > T) break;
                I L = t * (I)W, U = (t + h) * (I)W - 1;
                while ((U128)(root + 1) * (U128)(root + 1) < (U128)L) ++root;
                bool fg = ((U128)(root + 1) * (U128)(root + 1) > (U128)U) && (t >= fresh);
                I P_blk = pP[u + h] - pP[u];
                for (int sc = 0; sc < 2; ++sc) {
                    if (sc == 1 && !fg) continue;
                    HScopeAcc& A = acc[sc][hi];
                    A.blocks++;
                    A.sum_P += P_blk;
                    for (int i = 0; i < ny; ++i) {
                        I W_blk = pW[(size_t)(u + h) * ny + i] - pW[(size_t)u * ny + i];
                        I N_blk = pN[(size_t)(u + h) * ny + i] - pN[(size_t)u * ny + i];
                        A.sum_W[i] += W_blk;
                        A.sum_N[i] += N_blk;
                        I m = P_blk - W_blk;
                        if (m < A.min_m[i]) A.min_m[i] = m;
                        if (W_blk < P_blk) A.live_s[i]++;
                        if (W_blk + N_blk < P_blk) A.live_u[i]++;
                        if (P_blk > 0 && (A.max_Rn[i] < 0 || ratio_gt(W_blk, P_blk, A.max_Rn[i], A.max_Rd[i]))) {
                            A.max_Rn[i] = W_blk; A.max_Rd[i] = P_blk;
                        }
                    }
                }
            }
        }
    }

    cout << "SH_META " << W << " " << T << " " << z << " " << total_op_hits << "\n";
    for (int sc = 0; sc < 2; ++sc) {
        for (int hi = 0; hi < 8; ++hi) {
            const HScopeAcc& A = acc[sc][hi];
            cout << "SH_H " << sc << " " << hs[hi] << " " << A.blocks << " " << A.sum_P << "\n";
            if (A.blocks == 0) continue;
            for (int i = 0; i < ny; ++i) {
                cout << "SH_Y " << sc << " " << hs[hi] << " " << heads[i] << " "
                     << A.sum_W[i] << " " << A.sum_N[i] << " " << A.live_s[i] << " " << A.live_u[i] << " "
                     << A.min_m[i] << " " << A.max_Rn[i] << " " << A.max_Rd[i] << "\n";
            }
        }
    }
    return 0;
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    cin.tie(nullptr);
    assert(argc >= 2);
    string mode = argv[1];
    if (mode == "scan") return cmd_scan(argc, argv);
    if (mode == "profile_caps") return cmd_profile_caps(argc, argv);
    if (mode == "shell") return cmd_shell(argc, argv);
    if (mode == "slice_heights") return cmd_slice_heights(argc, argv);
    assert(false && "unknown mode");
    return 1;
}
