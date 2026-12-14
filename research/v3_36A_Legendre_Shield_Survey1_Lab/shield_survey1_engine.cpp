// Exact integer EFT factor-readout engine for v3.36A Legendre Shield Survey 1.
// Implements exact compiled definitions from:
//   - Goldbach/Research/LegendreM7/{WideLeakYRoughCutoffs,MultiRulerShieldFallback,LegendreM7AShieldBridgeCapstone}.lean
//   - Goldbach/Research/JhObstruction/{JhBoard,JhShellGrid,JhSquareGap,JhWide,JhHeadSteps,JhHeadTurnover,JhM6Split,JhM6Trough}.lean
//   - research/CleanRoom_EFTNativeWaveClosure/{AdjacentWaveSquareCap,GrowingSquarefreeRuns}.lean
//
// Zero floating-point arithmetic anywhere. All prime generation uses EFT #171 wave propagation
// and #013/#163 exact pulse divisibility.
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

// #171 wave-bank prime generator up to limit (using W0 = 30 unit mask + #163 phase stepping).
static vector<int> build_prime_bank(int limit) {
    vector<int> primes;
    if (limit < 2) return primes;
    const int base_p[3] = {2, 3, 5};
    for (int p : base_p) if (p <= limit) primes.push_back(p);
    if (limit < 7) return primes;

    int root = (int)isqrt64(limit);
    // Small seed primes up to root via #171 first-owner pulse check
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

    // Segmented #163 phase-step wave marking over odd integers [7, limit]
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

    // Factor every unit slot x in waves [tile_lo, tile_end) using primes [q, isqrt(R)].
    void factor_tile(int tile_lo, int tile_end, I z, const vector<int>& bank,
                     vector<Slot>& slots, I& op_hits) const {
        const int nw = tile_end - tile_lo;
        const size_t nslots = (size_t)nw * (size_t)C;
        slots.resize(nslots);
        for (int dw = 0; dw < nw; ++dw) {
            I base_x = (I)(tile_lo + dw) * W;
            Slot* row = slots.data() + (size_t)dw * C;
            for (int j = 0; j < C; ++j) {
                row[j] = {base_x + unit[j], 0, 0, 0, 0, 0, 3}; // sqfree=1, is_sq=1
            }
        }
        const I L = (I)tile_lo * W;
        const I R = (I)tile_end * W - 1;
        for (int p : bank) {
            if (p < q) continue;
            if ((I)p * p > R) break;
            I u_lo = max<I>(p, (L - 1) / p + 1);
            I u_hi = R / p;
            if (u_lo > u_hi) continue;
            I first = position(u_lo);
            I last = position(u_hi + 1);
            I offset = (first / C) * W;
            int j = (int)(first % C);
            const bool is_early = (p <= z);
            const I p_p2 = (I)p * (p + 2);
            for (I i = first; i < last; ++i) {
                I u = offset + unit[j];
                if (++j == C) { j = 0; offset += W; }
                I x = (I)p * u;
                int dw = (int)(x / W - tile_lo);
                int r = (int)(x - (I)(tile_lo + dw) * W);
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
                    // Since u >= p, p*p <= x is guaranteed.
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

// Exact ratio comparison a1/b1 > a2/b2 (with b1, b2 > 0) using U128.
static inline bool ratio_gt(I a1, I b1, I a2, I b2) {
    return (U128)a1 * (U128)b2 > (U128)a2 * (U128)b1;
}

// ============================================================================
// SUBCOMMAND 1: scan (Experiment 1 + Experiment 4 EFT-ON/OFF-1/OFF-2)
// ============================================================================
struct WideHit {
    int wave;
    int p;
    uint16_t bucket; // heads[bucket-1] < lpf <= heads[bucket]
    uint8_t species; // 0: om2_semi, 1: om2_sq, 2: om3, 3: om4+
    uint8_t sqfree_x; // 1 if mu(x)!=0 else 0
};

struct HeadStats {
    I spill_sum = 0;       // shieldSpill (wideSpill)
    I near_sum = 0;        // nearSpill
    I sp[4] = {0, 0, 0, 0}; // 0: om2_semi, 1: om2_sq, 2: om3, 3: om4+
    I cube_sp[4] = {0, 0, 0, 0};
    I noncube_sp[4] = {0, 0, 0, 0};
    I sqfree_x_spill = 0;
    I nonsqfree_x_spill = 0;

    // Split (shieldSpill < blockPure) tracking
    I live_split = 0;
    I no_X_split = 0;     // shieldSpill + X < P
    I min_margin_split = (1LL << 60);
    int min_margin_split_t = 0;
    I max_R_num = -1, max_R_den = 1;
    int max_R_t = 0;

    // Trough-specific tracking for split margin
    I split_troughs = 0;
    I trough_max_R_num = -1, trough_max_R_den = 1;
    int trough_max_R_t = 0;
    I trough_min_margin = (1LL << 60);
    int trough_min_margin_t = 0;

    // Unsplit (headSpill = wide + near < blockPure) tracking
    I live_unsplit = 0;
    I no_X_unsplit = 0;   // headSpill + X < P
    I min_margin_unsplit = (1LL << 60);
    int min_margin_unsplit_t = 0;
    I max_Runsplit_num = -1, max_Runsplit_den = 1;
    int max_Runsplit_t = 0;

    // Source trimming (summed over eligible blocks)
    I trimmed_sources_sum = 0;

    // Trough state machine (fresh_gap sequence)
    int last_t = 0;
    I prior_m = 0;
    bool possible = false;

    void close_trough() {
        if (possible) {
            ++split_troughs;
            if (prior_m < trough_min_margin) {
                trough_min_margin = prior_m;
                trough_min_margin_t = last_t;
            }
            // Note: trough_max_R updated when confirming trough below
        }
        possible = false;
        last_t = 0;
    }

    // Track last block's P and spill for trough max_R reporting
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

    void add_block(int t, I P, I X, I wide, I near, I trimmed_src) {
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

        // Trough state machine on m_split
        if (t != last_t + 1) {
            finish_stream();
        }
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

        // Unsplit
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

static int cmd_scan(int argc, char** argv) {
    // args: scan W h T z fresh max_head_prime
    assert(argc == 8);
    const int W = std::stoi(argv[2]);
    const int h = std::stoi(argv[3]);
    const int T = std::stoi(argv[4]);
    const int z = std::stoi(argv[5]);
    const int fresh = std::stoi(argv[6]);
    const int max_y_req = std::stoi(argv[7]);

    const I U_max = (I)(T + h) * W - 1;
    assert((U128)z * z * z <= (U128)U_max && (U128)U_max < (U128)(z + 1) * (z + 1) * (z + 1));
    const int sqrt_U = (int)isqrt64(U_max);

    vector<int> bank = build_prime_bank(sqrt_U);
    UnitGrid grid(W, bank);

    // pi[x] for x <= sqrt_U
    vector<int> pi(sqrt_U + 1, 0);
    {
        size_t bi = 0;
        for (int x = 1; x <= sqrt_U; ++x) {
            pi[x] = pi[x - 1];
            if (bi < bank.size() && bank[bi] == x) { ++pi[x]; ++bi; }
        }
    }
    auto late_cnt = [&](I top) -> I {
        if (top <= z) return 0;
        int cap = (int)min<I>(top, sqrt_U);
        return max(0, pi[cap] - pi[z]);
    };

    // Build head list: all primes from base_p up to min(z, max_y_req), plus z if not included.
    vector<int> heads;
    for (int p : bank) {
        if (p < grid.base_p) continue;
        if (p > z) break;
        if (p <= max_y_req) heads.push_back(p);
    }
    if (heads.empty() || heads.back() < z) heads.push_back(z);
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

    vector<std::pair<int, int>> slices;
    {
        int lo, hi;
        while (cin >> lo >> hi) {
            assert(lo >= 1 && lo <= hi && hi <= T);
            slices.push_back({lo, hi});
        }
    }

    // 0 = all, 1 = fresh_gap
    ScopeScan scopes[2] = {ScopeScan(ny), ScopeScan(ny)};
    I total_op_hits = 0;
    I total_cube_asserts = 0;

    // Choose tile size so slots fit comfortably in cache/RAM (~4M slots)
    const int tile_waves = max(h + 4, min(65536, max(16, 4000000 / grid.C)));

    for (auto [s_lo, s_hi] : slices) {
        const int w_start = s_lo;
        const int w_end = s_hi + h;
        const int nw_total = w_end - w_start;

        // Per-wave summaries across the slice (small enough to process in tiles)
        vector<int> w_S(nw_total, 0), w_H(nw_total, 0), w_X(nw_total, 0), w_P(nw_total, 0), w_B(nw_total, 0);
        // Flat per-wave bucket arrays: nw_total * ny
        vector<int> w_wide((size_t)nw_total * ny, 0);
        vector<int> w_near((size_t)nw_total * ny, 0);
        vector<WideHit> hits;

        vector<Slot> slots;
        for (int t0 = w_start; t0 < w_end; t0 += tile_waves) {
            int t1 = min(w_end, t0 + tile_waves);
            grid.factor_tile(t0, t1, z, bank, slots, total_op_hits);
            for (int w = t0; w < t1; ++w) {
                const int wi = w - w_start;
                const Slot* row = slots.data() + (size_t)(w - t0) * grid.C;
                int S = 0, H = 0, X = 0, P = 0, B = 0;
                int* wb = w_wide.data() + (size_t)wi * ny;
                int* nb = w_near.data() + (size_t)wi * ny;
                for (int j = 0; j < grid.C; ++j) {
                    const Slot& s = row[j];
                    const bool is_sq = (s.flags & 2) != 0;
                    if (!is_sq) {
                        ++S;
                        H += s.early_cnt;
                        if (s.early_cnt > 1) X += (s.early_cnt - 1);
                        if (s.omega == 1) ++P;
                    }
                    const I x = (I)w * W + grid.unit[j];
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
                                hits.push_back({w, p, b, sp_code, (uint8_t)(s.flags & 1)});
                            }
                        }
                    }
                }
                assert(P + H + B == S + X);
                w_S[wi] = S; w_H[wi] = H; w_X[wi] = X; w_P[wi] = P; w_B[wi] = B;
            }
        }

        // Determine SquareGap for every block t in [s_lo, s_hi]
        const int nb_slice = s_hi - s_lo + 1;
        vector<uint8_t> is_fg(nb_slice, 0);
        I root = isqrt64((I)s_lo * W - 1);
        for (int t = s_lo; t <= s_hi; ++t) {
            I L = (I)t * W, U = (I)(t + h) * W - 1;
            while ((root + 1) * (root + 1) < L) ++root;
            bool gap = (root + 1) * (root + 1) > U;
            if (gap && t >= fresh) is_fg[t - s_lo] = 1;
        }

        // Accumulate sliding window totals over [s_lo, s_hi]
        I cur_S = 0, cur_H = 0, cur_X = 0, cur_P = 0, cur_B = 0;
        vector<int> cur_w(ny, 0), cur_n(ny, 0);
        for (int i = 0; i < h; ++i) {
            cur_S += w_S[i]; cur_H += w_H[i]; cur_X += w_X[i]; cur_P += w_P[i]; cur_B += w_B[i];
            for (int k = 0; k < ny; ++k) {
                cur_w[k] += w_wide[(size_t)i * ny + k];
                cur_n[k] += w_near[(size_t)i * ny + k];
            }
        }

        for (int idx = 0; idx < nb_slice; ++idx) {
            int t = s_lo + idx;
            I U = (I)(t + h) * W - 1;
            I r_late = late_cnt(isqrt64(U));
            I r_wide = late_cnt(isqrt64(U / 2));

            // Suffix sums over bucket index -> head y = heads[i] receives buckets k > i
            vector<I> suff_w(ny, 0), suff_n(ny, 0);
            I sw = 0, sn = 0;
            for (int i = ny - 1; i >= 0; --i) {
                suff_w[i] = sw;
                suff_n[i] = sn;
                sw += cur_w[i];
                sn += cur_n[i];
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
                cur_S += w_S[in_i] - w_S[out_i];
                cur_H += w_H[in_i] - w_H[out_i];
                cur_X += w_X[in_i] - w_X[out_i];
                cur_P += w_P[in_i] - w_P[out_i];
                cur_B += w_B[in_i] - w_B[out_i];
                for (int k = 0; k < ny; ++k) {
                    cur_w[k] += w_wide[(size_t)in_i * ny + k] - w_wide[(size_t)out_i * ny + k];
                    cur_n[k] += w_near[(size_t)in_i * ny + k] - w_near[(size_t)out_i * ny + k];
                }
            }
        }

        // Accumulate species + strict-cube/non-cube + sqfree_x breakdowns via difference arrays over heads
        // For each scope (0=all, 1=fresh_gap):
        for (int sc = 0; sc < 2; ++sc) {
            vector<array<I, 4>> d_sp(ny + 1, {0, 0, 0, 0});
            vector<array<I, 4>> d_cube(ny + 1, {0, 0, 0, 0});
            vector<array<I, 4>> d_noncube(ny + 1, {0, 0, 0, 0});
            vector<I> d_sqf(ny + 1, 0), d_nsqf(ny + 1, 0);

            for (const WideHit& wh : hits) {
                int tl = max(s_lo, wh.wave - h + 1);
                int tr = min(s_hi, wh.wave);
                int mult = 0;
                for (int t = tl; t <= tr; ++t) {
                    if (sc == 1 && !is_fg[t - s_lo]) continue;
                    ++mult;
                    U128 U_blk = (U128)((I)(t + h) * W - 1);
                    U128 p_u = (U128)wh.p;
                    // Find smallest m in [0, wh.bucket) such that p * (heads[m]+1)^3 > U_blk
                    // cube_y is strictly increasing, so binary search in [0, wh.bucket).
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
                        // Lean theorem wideLeaks_pure_two_factor_of_cube_cutoff:
                        // strictly in cube zone => bigOmega(u) == 2 (species 0 or 1)!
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

    // Finalize trough streams & verify exact conservation identities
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
// SUBCOMMAND 2: shell (Experiment 2 + Experiment 4 EFT-OFF-3)
// Exact vertical sweep of shell (N^2, (N+1)^2) via W_base=6 factorization.
// ============================================================================
struct LeakEvent6 {
    int w6;
    uint16_t bucket;
    uint8_t is_near;
};

static int cmd_shell(int argc, char** argv) {
    // args: shell N max_head_prime
    assert(argc == 4);
    const I N = std::stoll(argv[2]);
    const int max_y_req = std::stoi(argv[3]);

    const I L_shell = N * N + 1;
    const I U_shell = (N + 1) * (N + 1) - 1;
    const int z = (int)icbrt64(U_shell);
    const int sqrt_U = (int)N; // since U_shell = (N+1)^2 - 1, isqrt(U_shell) = N

    vector<int> bank = build_prime_bank(sqrt_U);
    UnitGrid grid6(6, bank);

    // Active primorial levels 6 <= W <= N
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

    // Head list: all primes from 3 up to min(z, max_y_req), plus z if < max or needed
    vector<int> heads;
    for (int p : bank) {
        if (p < 3) continue;
        if (p > z) break;
        if (p <= max_y_req) heads.push_back(p);
    }
    if (heads.empty() || heads.back() < z) heads.push_back(z);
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

    // Factor every 6-wave in [base6, stop6) in cache-friendly tiles
    vector<uint8_t> P6(nw6, 0);
    vector<LeakEvent6> events;
    events.reserve((size_t)nw6);
    I total_op_hits = 0;
    I total_P1 = 0;

    // Tile over 6-waves (note: base6 can exceed 32-bit int! N=9.7e6 => N^2/6 = 1.56e13!)
    // So we implement 64-bit tile wave indexing directly for W=6!
    const int TILE6 = 500000; // 1M slots = 24MB
    vector<Slot> slots;
    for (int off = 0; off < nw6; off += TILE6) {
        int cur_nw = min(TILE6, nw6 - off);
        I t0 = base6 + off;
        I t1 = t0 + cur_nw;
        const size_t nslots = (size_t)cur_nw * 2;
        slots.resize(nslots);
        for (int dw = 0; dw < cur_nw; ++dw) {
            I bx = (t0 + dw) * 6;
            slots[(size_t)dw * 2]     = {bx + 1, 0, 0, 0, 0, 0, 3};
            slots[(size_t)dw * 2 + 1] = {bx + 5, 0, 0, 0, 0, 0, 3};
        }
        I L = t0 * 6;
        I R = t1 * 6 - 1;
        for (int p : bank) {
            if (p < 5) continue;
            if ((I)p * p > R) break;
            I u_lo = max<I>(p, (L - 1) / p + 1);
            I u_hi = R / p;
            if (u_lo > u_hi) continue;
            // Units mod 6 are 1 and 5: position(u) = (u/6)*2 + (u%6 >= 5 ? 1 : (u%6 >= 1 ? 0 : ...))
            auto pos6 = [](I u) -> I {
                I q6 = u / 6, r6 = u % 6;
                return q6 * 2 + (r6 > 1 ? 1 : 0) + (r6 > 5 ? 1 : 0);
            };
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
                // Shell contains NO squares!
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
                    if (s.omega == 2) {
                        ++B;
                    } else {
                        assert(s.omega >= 3 && s.lpf >= 5 && s.lpf <= (uint32_t)z);
                        uint16_t b = bucket[s.lpf];
                        events.push_back({w_idx, b, (uint8_t)(u < 2LL * p ? 1 : 0)});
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

    // For M6 parity: check unsplit min_M on all levels for y in {min(29,z), min(37,z), min(43,z)} and h in {2,3}
    vector<int> m6_ys;
    for (int ty : {29, 37, 43}) {
        int vy = min(ty, z);
        if (std::find(m6_ys.begin(), m6_ys.end(), vy) == m6_ys.end()) m6_ys.push_back(vy);
    }

    // Evaluate each level W in levels
    for (size_t li = 0; li < levels.size(); ++li) {
        const int W = levels[li];
        const int bp = level_base_p[li];
        const int j = W / 6;
        const I t_start = (N * N) / W + 1;
        const I t_end = ((N + 1) * (N + 1)) / W;
        const int H_mark = (int)(t_end - t_start);
        assert(H_mark >= 1);
        const int a6 = (int)(t_start * j - base6);
        const int b6 = (int)(t_end * j - base6);
        assert(0 <= a6 && a6 < b6 && b6 <= nw6);

        // First: M6 parity (unsplit min_M for h=2,3 at m6_ys) on ALL levels
        // Build per-W-wave P and total unsplit spill for each m6_y
        vector<int> wP(H_mark, 0);
        for (int wi = 0; wi < H_mark; ++wi) {
            int sum_p = 0;
            for (int k = 0; k < j; ++k) sum_p += P6[a6 + wi * j + k];
            wP[wi] = sum_p;
        }
        vector<int> pP(H_mark + 1, 0);
        for (int wi = 0; wi < H_mark; ++wi) pP[wi + 1] = pP[wi] + wP[wi];

        // Determine legal head indices for this level W: heads[i] >= bp
        int first_hi = 0;
        while (first_hi < ny && heads[first_hi] < bp) ++first_hi;

        // M6 parity check using unsplit spill for each y in m6_ys
        for (int my : m6_ys) {
            int yi = (int)(std::lower_bound(heads.begin(), heads.end(), my) - heads.begin());
            assert(yi < ny && heads[yi] == my);
            vector<int> wSp(H_mark, 0);
            for (const auto& ev : events) {
                if (ev.w6 < a6 || ev.w6 >= b6) continue;
                if (ev.bucket > yi) {
                    wSp[(ev.w6 - a6) / j] += 1;
                }
            }
            vector<int> pSp(H_mark + 1, 0);
            for (int wi = 0; wi < H_mark; ++wi) pSp[wi + 1] = pSp[wi] + wSp[wi];
            for (int h : {2, 3}) {
                int blocks = max(0, H_mark - h + 1);
                I min_M = (1LL << 60), max_M = -(1LL << 60);
                int live = 0;
                for (int u = 0; u < blocks; ++u) {
                    I m = (pP[u + h] - pP[u]) - (pSp[u + h] - pSp[u]);
                    if (m < min_M) min_M = m;
                    if (m > max_M) max_M = m;
                    if (m > 0) ++live;
                }
                if (blocks == 0) { min_M = 0; max_M = 0; }
                cout << "M6PAR " << W << " " << t_start << " " << H_mark << " " << h << " " << my
                     << " " << blocks << " " << live << " " << min_M << " " << max_M << "\n";
            }
        }

        // Detailed shieldSpill analysis on the top 3 active rulers (always includes W_top, W_pred, and W_6=30030 when W_8 active!)
        if (li + 3 < levels.size()) continue;

        // Build per-W-wave wide & near bucket counts: H_mark * ny
        // (For top 3 rulers, H_mark is <= ~1000, so H_mark * ny <= 60K ints = 240KB!)
        // Wait: if H_mark is large (e.g. N=1e7, W=30030 => H_mark=645; W=2310 => 8400), still tiny (<2MB)!
        vector<int> wb((size_t)H_mark * ny, 0);
        vector<int> nb((size_t)H_mark * ny, 0);
        for (const auto& ev : events) {
            if (ev.w6 < a6 || ev.w6 >= b6) continue;
            int wi = (ev.w6 - a6) / j;
            if (ev.is_near) nb[(size_t)wi * ny + ev.bucket] += 1;
            else wb[(size_t)wi * ny + ev.bucket] += 1;
        }
        // Convert each wave's buckets into suffix sums (spill at head heads[i])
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

        // Heights to test on this level: h=1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 64, 128, 256, H_mark (deduped, <= H_mark)
        vector<int> test_hs;
        for (int ch : {1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 64, 128, 256, H_mark}) {
            if (ch >= 1 && ch <= H_mark && std::find(test_hs.begin(), test_hs.end(), ch) == test_hs.end()) {
                test_hs.push_back(ch);
            }
        }
        std::sort(test_hs.begin(), test_hs.end());

        // Representative report heads + find exact y_min_shell (split & unsplit) for EVERY h in test_hs
        const vector<int> probe_ys = {29, 37, 43, 53, 67, 97};
        for (int h : test_hs) {
            int blocks = H_mark - h + 1;
            int y_min_split = -1, y_min_unsplit = -1, y_mean_cross = -1;
            for (int i = first_hi; i < ny; ++i) {
                bool all_pass_s = true, all_pass_u = true;
                I sum_P_blk = 0, sum_W_blk = 0;
                for (int u = 0; u < blocks; ++u) {
                    I P_blk = pP[u + h] - pP[u];
                    I W_blk = pWide[(size_t)(u + h) * ny + i] - pWide[(size_t)u * ny + i];
                    I N_blk = pNear[(size_t)(u + h) * ny + i] - pNear[(size_t)u * ny + i];
                    sum_P_blk += P_blk;
                    sum_W_blk += W_blk;
                    if (W_blk >= P_blk) all_pass_s = false;
                    if (W_blk + N_blk >= P_blk) all_pass_u = false;
                }
                if (y_min_split < 0 && all_pass_s) y_min_split = heads[i];
                if (y_min_unsplit < 0 && all_pass_u) y_min_unsplit = heads[i];
                if (y_mean_cross < 0 && sum_W_blk < sum_P_blk) y_mean_cross = heads[i];
            }
            cout << "LVL_H " << W << " " << t_start << " " << H_mark << " " << h << " " << blocks
                 << " " << y_min_split << " " << y_min_unsplit << " " << y_mean_cross << "\n";

            // Emit detailed stats at key heads: {y_min_split, 37, 43, 53, 67, 97, z} (clipped to legal range)
            vector<int> emit_is;
            auto add_y = [&](int yv) {
                if (yv < bp) return;
                int y_clip = min(yv, z);
                auto it = std::lower_bound(heads.begin(), heads.end(), y_clip);
                if (it != heads.end() && *it == y_clip) {
                    int idx = (int)(it - heads.begin());
                    if (idx >= first_hi && std::find(emit_is.begin(), emit_is.end(), idx) == emit_is.end())
                        emit_is.push_back(idx);
                }
            };
            if (y_min_split > 0) add_y(y_min_split);
            for (int py : probe_ys) add_y(py);
            add_y(z);
            std::sort(emit_is.begin(), emit_is.end());

            for (int i : emit_is) {
                I sum_P_blk = 0, sum_W_blk = 0, sum_N_blk = 0;
                I min_m = (1LL << 60), max_R_n = -1, max_R_d = 1, min_R_n = -1, min_R_d = 1;
                int live_s = 0, live_u = 0;
                for (int u = 0; u < blocks; ++u) {
                    I P_blk = pP[u + h] - pP[u];
                    I W_blk = pWide[(size_t)(u + h) * ny + i] - pWide[(size_t)u * ny + i];
                    I N_blk = pNear[(size_t)(u + h) * ny + i] - pNear[(size_t)u * ny + i];
                    sum_P_blk += P_blk;
                    sum_W_blk += W_blk;
                    sum_N_blk += N_blk;
                    I m = P_blk - W_blk;
                    if (m < min_m) min_m = m;
                    if (W_blk < P_blk) ++live_s;
                    if (W_blk + N_blk < P_blk) ++live_u;
                    if (max_R_n < 0 || ratio_gt(W_blk, P_blk, max_R_n, max_R_d)) { max_R_n = W_blk; max_R_d = P_blk; }
                    if (min_R_n < 0 || ratio_gt(min_R_n, min_R_d, W_blk, P_blk)) { min_R_n = W_blk; min_R_d = P_blk; }
                }
                cout << "LVL_Y " << W << " " << h << " " << heads[i] << " "
                     << sum_P_blk << " " << sum_W_blk << " " << sum_N_blk << " "
                     << live_s << " " << live_u << " " << min_m << " "
                     << max_R_n << " " << max_R_d << " " << min_R_n << " " << min_R_d << "\n";
            }
        }
    }
    return 0;
}

// ============================================================================
// SUBCOMMAND 3: sqfree (Experiment 3: GEM-07(a) GrowingSquarefreeRuns Coupling)
// ============================================================================
static int cmd_sqfree(int argc, char** argv) {
    // args: sqfree W T z y1,y2,...
    assert(argc == 6);
    const int W = std::stoi(argv[2]);
    const int T = std::stoi(argv[3]);
    const int z = std::stoi(argv[4]);
    const string y_list_str = argv[5];

    vector<int> ys;
    {
        size_t pos = 0;
        while (pos < y_list_str.size()) {
            size_t comma = y_list_str.find(',', pos);
            string tok = (comma == string::npos) ? y_list_str.substr(pos) : y_list_str.substr(pos, comma - pos);
            int v = std::stoi(tok);
            if (v <= z) ys.push_back(v);
            if (comma == string::npos) break;
            pos = comma + 1;
        }
    }
    std::sort(ys.begin(), ys.end());
    ys.erase(std::unique(ys.begin(), ys.end()), ys.end());
    const int ny = (int)ys.size();

    const int max_h = 6;
    const I U_max = (I)(T + max_h) * W - 1;
    assert((U128)U_max < (U128)(z + 1) * (z + 1) * (z + 1));
    const int sqrt_U = (int)isqrt64(U_max);

    vector<int> bank = build_prime_bank(sqrt_U);
    UnitGrid grid(W, bank);

    vector<std::pair<int, int>> slices;
    {
        int lo, hi;
        while (cin >> lo >> hi) {
            assert(lo >= W && lo <= hi && hi <= T);
            slices.push_back({lo, hi});
        }
    }

    const int hs[4] = {2, 3, 4, 6};
    struct HAcc {
        I blocks = 0;
        I shared_lanes_sum = 0;
        I shared_lanes_min = (1LL << 60);
        I shared_lanes_max = 0;
        I P_all = 0;
        I P_shared = 0;
        vector<I> spill_all, spill_x_sqfree, spill_x_nonsqfree;
        vector<I> spill_p_dvd_u, spill_a2_dvd_u, spill_both_sq;
        vector<I> spill_shared_lanes;
        vector<I> max_R_all_n, max_R_all_d;
        vector<I> max_R_sqf_n, max_R_sqf_d;
        vector<I> max_R_shared_n, max_R_shared_d;
        explicit HAcc(int ny_)
            : spill_all(ny_, 0), spill_x_sqfree(ny_, 0), spill_x_nonsqfree(ny_, 0),
              spill_p_dvd_u(ny_, 0), spill_a2_dvd_u(ny_, 0), spill_both_sq(ny_, 0),
              spill_shared_lanes(ny_, 0),
              max_R_all_n(ny_, -1), max_R_all_d(ny_, 1),
              max_R_sqf_n(ny_, -1), max_R_sqf_d(ny_, 1),
              max_R_shared_n(ny_, -1), max_R_shared_d(ny_, 1) {}
    };
    vector<HAcc> acc(4, HAcc(ny));

    I total_op_hits = 0;
    const int tile_waves = max(max_h + 4, min(16384, max(16, 4000000 / grid.C)));

    for (auto [s_lo, s_hi] : slices) {
        const int w_start = s_lo;
        const int w_end = s_hi + max_h;
        const int nw = w_end - w_start;

        // Per-wave, per-lane compact info:
        // sqfree_mask: nw * C bytes (1 if squarefree, 0 otherwise)
        // is_prime_mask: nw * C bytes (1 if prime)
        // And per-wave wide leak events with lane index j, lpf, sqfree flags!
        struct LaneLeak {
            int j;
            uint32_t lpf;
            uint8_t sqfree_x;
            uint8_t p_dvd_u;
            uint8_t a2_dvd_u;
        };
        vector<uint8_t> sqf_grid((size_t)nw * grid.C, 0);
        vector<uint8_t> prm_grid((size_t)nw * grid.C, 0);
        vector<vector<LaneLeak>> wave_leaks(nw);

        vector<Slot> slots;
        for (int t0 = w_start; t0 < w_end; t0 += tile_waves) {
            int t1 = min(w_end, t0 + tile_waves);
            grid.factor_tile(t0, t1, z, bank, slots, total_op_hits);
            for (int w = t0; w < t1; ++w) {
                int wi = w - w_start;
                const Slot* row = slots.data() + (size_t)(w - t0) * grid.C;
                uint8_t* sqr = sqf_grid.data() + (size_t)wi * grid.C;
                uint8_t* prr = prm_grid.data() + (size_t)wi * grid.C;
                auto& wl = wave_leaks[wi];
                for (int j = 0; j < grid.C; ++j) {
                    const Slot& s = row[j];
                    sqr[j] = (uint8_t)(s.flags & 1);
                    prr[j] = (uint8_t)(s.omega == 1 ? 1 : 0);
                    const I x = (I)w * W + grid.unit[j];
                    const uint32_t lates[2] = {s.late1, s.late2};
                    for (int li = 0; li < 2; ++li) {
                        int p = (int)lates[li];
                        if (!p) break;
                        I u = x / p;
                        if (s.omega >= 3 && u >= 2LL * p) {
                            uint8_t p_du = (uint8_t)(pulse(p, u) ? 1 : 0);
                            uint8_t a2_du = (uint8_t)((s.flags & 8) ? 1 : 0);
                            uint8_t sqx = (uint8_t)(s.flags & 1);
                            assert((sqx == 1) == (p_du == 0 && a2_du == 0));
                            wl.push_back({j, s.lpf, sqx, p_du, a2_du});
                        }
                    }
                }
            }
        }

        // For each block start t in [s_lo, s_hi] and each h in {2, 3, 4, 6}
        const int nb_slice = s_hi - s_lo + 1;
        // Maintain per-lane consecutive squarefree run length ending/starting at wi!
        // Specifically: run_len[j] = number of consecutive waves starting at wi where lane j is squarefree (capped at 6).
        vector<uint8_t> run_len((size_t)nb_slice * grid.C, 0);
        for (int idx = 0; idx < nb_slice; ++idx) {
            uint8_t* rl = run_len.data() + (size_t)idx * grid.C;
            for (int j = 0; j < grid.C; ++j) {
                uint8_t r = 0;
                while (r < max_h && sqf_grid[(size_t)(idx + r) * grid.C + j]) ++r;
                rl[j] = r;
            }
        }

        // Precompute per-wave total P and per-y spills (all, sqf, nsqf, p_du, a2_du, both)
        vector<int> w_P(nw, 0);
        vector<int> w_sp_all((size_t)nw * ny, 0);
        vector<int> w_sp_sqf((size_t)nw * ny, 0);
        vector<int> w_sp_nsqf((size_t)nw * ny, 0);
        vector<int> w_sp_pdu((size_t)nw * ny, 0);
        vector<int> w_sp_a2du((size_t)nw * ny, 0);
        vector<int> w_sp_both((size_t)nw * ny, 0);
        for (int wi = 0; wi < nw; ++wi) {
            int p_cnt = 0;
            const uint8_t* prr = prm_grid.data() + (size_t)wi * grid.C;
            for (int j = 0; j < grid.C; ++j) p_cnt += prr[j];
            w_P[wi] = p_cnt;
            for (const auto& lk : wave_leaks[wi]) {
                for (int yi = 0; yi < ny; ++yi) {
                    if ((int)lk.lpf > ys[yi]) {
                        size_t off = (size_t)wi * ny + yi;
                        w_sp_all[off]++;
                        if (lk.sqfree_x) w_sp_sqf[off]++;
                        else {
                            w_sp_nsqf[off]++;
                            if (lk.p_dvd_u && lk.a2_dvd_u) w_sp_both[off]++;
                            else if (lk.p_dvd_u) w_sp_pdu[off]++;
                            else w_sp_a2du[off]++;
                        }
                    }
                }
            }
        }

        // Accumulate for each h in {2, 3, 4, 6}
        for (int hi = 0; hi < 4; ++hi) {
            const int h = hs[hi];
            HAcc& A = acc[hi];
            for (int idx = 0; idx < nb_slice; ++idx) {
                A.blocks++;
                const uint8_t* rl = run_len.data() + (size_t)idx * grid.C;
                I shared_cnt = 0;
                I P_sh = 0;
                for (int j = 0; j < grid.C; ++j) {
                    if (rl[j] >= h) {
                        ++shared_cnt;
                        for (int d = 0; d < h; ++d) P_sh += prm_grid[(size_t)(idx + d) * grid.C + j];
                    }
                }
                A.shared_lanes_sum += shared_cnt;
                if (shared_cnt < A.shared_lanes_min) A.shared_lanes_min = shared_cnt;
                if (shared_cnt > A.shared_lanes_max) A.shared_lanes_max = shared_cnt;

                I P_tot = 0;
                for (int d = 0; d < h; ++d) P_tot += w_P[idx + d];
                A.P_all += P_tot;
                A.P_shared += P_sh;

                vector<I> blk_sh(ny, 0);
                for (int d = 0; d < h; ++d) {
                    for (const auto& lk : wave_leaks[idx + d]) {
                        if (rl[lk.j] >= h) {
                            // Note: since rl[lk.j] >= h, x in wave idx+d is GUARANTEED squarefree!
                            assert(lk.sqfree_x == 1);
                            for (int yi = 0; yi < ny; ++yi) {
                                if ((int)lk.lpf > ys[yi]) blk_sh[yi]++;
                            }
                        }
                    }
                }

                for (int yi = 0; yi < ny; ++yi) {
                    I sa = 0, ss = 0, sn = 0, sp = 0, sa2 = 0, sb = 0;
                    for (int d = 0; d < h; ++d) {
                        size_t off = (size_t)(idx + d) * ny + yi;
                        sa += w_sp_all[off];
                        ss += w_sp_sqf[off];
                        sn += w_sp_nsqf[off];
                        sp += w_sp_pdu[off];
                        sa2 += w_sp_a2du[off];
                        sb += w_sp_both[off];
                    }
                    A.spill_all[yi] += sa;
                    A.spill_x_sqfree[yi] += ss;
                    A.spill_x_nonsqfree[yi] += sn;
                    A.spill_p_dvd_u[yi] += sp;
                    A.spill_a2_dvd_u[yi] += sa2;
                    A.spill_both_sq[yi] += sb;
                    A.spill_shared_lanes[yi] += blk_sh[yi];

                    if (P_tot > 0) {
                        if (A.max_R_all_n[yi] < 0 || ratio_gt(sa, P_tot, A.max_R_all_n[yi], A.max_R_all_d[yi])) {
                            A.max_R_all_n[yi] = sa; A.max_R_all_d[yi] = P_tot;
                        }
                        if (A.max_R_sqf_n[yi] < 0 || ratio_gt(ss, P_tot, A.max_R_sqf_n[yi], A.max_R_sqf_d[yi])) {
                            A.max_R_sqf_n[yi] = ss; A.max_R_sqf_d[yi] = P_tot;
                        }
                    }
                    if (P_sh > 0) {
                        if (A.max_R_shared_n[yi] < 0 || ratio_gt(blk_sh[yi], P_sh, A.max_R_shared_n[yi], A.max_R_shared_d[yi])) {
                            A.max_R_shared_n[yi] = blk_sh[yi]; A.max_R_shared_d[yi] = P_sh;
                        }
                    }
                }
            }
        }
    }

    cout << "SQFREE_META " << W << " " << T << " " << z << " " << grid.C << " " << grid.q << " " << total_op_hits << "\n";
    for (int hi = 0; hi < 4; ++hi) {
        const HAcc& A = acc[hi];
        cout << "SQFREE_H " << hs[hi] << " " << A.blocks << " "
             << A.shared_lanes_sum << " " << A.shared_lanes_min << " " << A.shared_lanes_max << " "
             << A.P_all << " " << A.P_shared << "\n";
        for (int yi = 0; yi < ny; ++yi) {
            cout << "SQFREE_Y " << hs[hi] << " " << ys[yi] << " "
                 << A.spill_all[yi] << " " << A.spill_x_sqfree[yi] << " " << A.spill_x_nonsqfree[yi] << " "
                 << A.spill_p_dvd_u[yi] << " " << A.spill_a2_dvd_u[yi] << " " << A.spill_both_sq[yi] << " "
                 << A.spill_shared_lanes[yi] << " "
                 << A.max_R_all_n[yi] << " " << A.max_R_all_d[yi] << " "
                 << A.max_R_sqf_n[yi] << " " << A.max_R_sqf_d[yi] << " "
                 << A.max_R_shared_n[yi] << " " << A.max_R_shared_d[yi] << "\n";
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
    if (mode == "shell") return cmd_shell(argc, argv);
    if (mode == "sqfree") return cmd_sqfree(argc, argv);
    assert(false && "unknown mode");
    return 1;
}
