// Round 7.5 Single-Header C++17 Accelerator — Coset-Step Bisection Periodic Prefix
// Folding (W_6 = 30,030 & W_7 = 510,510), #171 Square-Extension Bank, #172 Signed
// 2D Quadratic-Strip Clipping, and Exact Verified Dinic Min-Cut.
// Pure exact integer arithmetic (uint64_t / __int128), zero floats, zero runtime GCD.
#pragma once

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <limits>
#include <queue>
#include <unordered_map>
#include <vector>

namespace eft_r75 {

using U64 = uint64_t;
using U128 = unsigned __int128;
using I128 = __int128;

inline U64 exact_iroot(U64 x, int e) {
    if (e <= 1 || x <= 1) return x;
    U64 lo = 0, hi = 1;
    auto ok = [&](U64 v) {
        U128 a = 1;
        for (int i = 0; i < e; ++i) {
            a *= v;
            if (a > x) return false;
        }
        return true;
    };
    while (ok(hi)) hi <<= 1;
    while (hi - lo > 1) {
        U64 mid = lo + ((hi - lo) >> 1);
        if (ok(mid)) lo = mid;
        else hi = mid;
    }
    return lo;
}

// #172.quadratic_strip_clip (division-free, b*c > 0)
inline bool quadratic_strip_contains(int64_t b, int64_t c, U64 q, U64 u, U64 L, U64 U) {
    I128 bc = static_cast<I128>(b) * static_cast<I128>(c);
    assert(bc > 0);
    I128 t = static_cast<I128>(b) * static_cast<I128>(q) + static_cast<I128>(c) * static_cast<I128>(u);
    I128 d = static_cast<I128>(b) * static_cast<I128>(q) - static_cast<I128>(c) * static_cast<I128>(u);
    I128 tt = t * t;
    I128 dd = d * d;
    I128 four_bc = 4 * bc;
    return (tt - four_bc * static_cast<I128>(U) <= dd) && (dd <= tt - four_bc * static_cast<I128>(L));
}

// Cofactor-Stride Locking bound: W | (z_2 - z_1) => count <= (z_max - z_min)/W + 1
inline U64 cofactor_stride_bound(U64 z_min, U64 z_max, U64 W) {
    if (z_max < z_min) return 0;
    return (z_max - z_min) / W + 1;
}

struct FrozenPrefixAccelerator {
    U64 bank_limit = 0;
    int frozen_depth = 7; // W_7 = 17# = 510,510 (fits cleanly in ~2 MB L3 cache!)
    std::vector<uint32_t> primes;
    std::vector<uint32_t> pi0;
    std::vector<U64> periods;
    std::vector<U64> totients;
    std::vector<std::vector<uint32_t>> prefix_tables;
    std::unordered_map<U64, U64> pi_cache;

    // Exact operation counters
    U64 phi_calls = 0;
    U64 phi_periodic_folds = 0;
    U64 delta_calls = 0;
    U64 delta_periodic_folds = 0;
    U64 delta_equal_zero = 0;
    U64 pi_calls = 0;

    void init(U64 B, int depth = 7) {
        assert(B >= 17 && depth >= 1 && depth <= 7);
        bank_limit = B;
        frozen_depth = depth;
        primes.clear();
        std::vector<uint8_t> comp(B + 1, 0);
        comp[0] = comp[1] = 1;
        primes.push_back(2);
        U64 M = 2;
        while (M < B) {
            U64 T = std::min<U64>(B, (M + 1) * (M + 1) - 1);
            for (U64 p : primes) {
                if (p * p > T) break;
                U64 u_start = std::max<U64>(p, (M / p) + 1);
                U64 u_end = T / p;
                for (U64 u = u_start; u <= u_end; ++u) comp[u * p] = 1;
            }
            for (U64 n = M + 1; n <= T; ++n) {
                if (!comp[n]) primes.push_back(static_cast<uint32_t>(n));
            }
            M = T;
        }
        pi0.assign(B + 1, 0);
        for (U64 i = 1; i <= B; ++i) pi0[i] = pi0[i - 1] + (comp[i] == 0 ? 1u : 0u);

        periods.assign(depth + 1, 1);
        totients.assign(depth + 1, 1);
        prefix_tables.clear();
        prefix_tables.resize(depth + 1);
        prefix_tables[0] = {0, 1};
        for (int d = 1; d <= depth; ++d) {
            U64 p = primes[d - 1];
            periods[d] = periods[d - 1] * p;
            totients[d] = totients[d - 1] * (p - 1);
            std::vector<uint8_t> alive(periods[d] + 1, 1);
            alive[0] = 0;
            for (int k = 0; k < d; ++k) {
                U64 pk = primes[k];
                U64 u_end = periods[d] / pk;
                for (U64 u = 1; u <= u_end; ++u) alive[u * pk] = 0;
            }
            prefix_tables[d].assign(periods[d] + 1, 0);
            uint32_t acc = 0;
            for (U64 r = 1; r <= periods[d]; ++r) {
                acc += alive[r];
                prefix_tables[d][r] = acc;
            }
            assert(acc == totients[d]);
        }
    }

    inline U64 phi_periodic(U64 x, int d) const {
        if (x == 0) return 0;
        if (d == 0) return x;
        U64 W = periods[d];
        return (x / W) * totients[d] + prefix_tables[d][x % W];
    }

    U64 phi(U64 x, int a) {
        phi_calls++;
        if (x == 0 || a == 0) return x;
        if (x <= primes[a - 1]) return 1;
        if (a <= frozen_depth) {
            phi_periodic_folds++;
            return phi_periodic(x, a);
        }
        if (x <= bank_limit && static_cast<U64>(primes[a - 1]) * primes[a - 1] > x) {
            return pi0[x] - static_cast<U64>(a) + 1;
        }
        U64 p = primes[a - 1];
        return phi(x, a - 1) - phi(x / p, a - 1);
    }

    U64 delta(U64 v, U64 u, int a) {
        delta_calls++;
        assert(u >= v);
        if (u == v) {
            delta_equal_zero++;
            return 0;
        }
        if (a == 0) return u - v;
        if (u <= primes[a - 1]) return v == 0 ? 1 : 0;
        if (a <= frozen_depth) {
            delta_periodic_folds++;
            return phi_periodic(u, a) - phi_periodic(v, a);
        }
        if (u <= bank_limit && static_cast<U64>(primes[a - 1]) * primes[a - 1] > u) {
            U64 lo = std::max<U64>(v, primes[a - 1]);
            return pi0[u] - pi0[lo] + (v == 0 ? 1 : 0);
        }
        U64 p = primes[a - 1];
        return delta(v, u, a - 1) - delta(v / p, u / p, a - 1);
    }

    static inline U64 isum(U64 i, U64 j) {
        return static_cast<U64>((static_cast<U128>(j - i) * static_cast<U128>(i + j - 1)) / 2);
    }

    U64 pi_count(U64 x) {
        pi_calls++;
        if (x < 2) return 0;
        if (x <= bank_limit) return pi0[x];
        auto it = pi_cache.find(x);
        if (it != pi_cache.end()) return it->second;
        int a = static_cast<int>(pi0[exact_iroot(x, 4)]);
        U64 b = pi0[exact_iroot(x, 2)];
        U64 c = pi0[exact_iroot(x, 3)];
        U64 r = phi(x, a);
        U64 two = 0;
        for (U64 i = a; i < b;) {
            U64 t = x / primes[i];
            U64 j = std::min<U64>(b, static_cast<U64>(std::upper_bound(primes.begin() + i, primes.begin() + b, x / t) - primes.begin()));
            U64 k = pi_count(t);
            two += (j - i) * k - isum(i, j);
            i = j;
        }
        U64 three = 0;
        for (U64 i = a; i < c; ++i) {
            U64 t = x / primes[i];
            U64 d = pi0[exact_iroot(t, 2)];
            for (U64 j = i; j < d;) {
                U64 q = t / primes[j];
                U64 z = std::min<U64>(d, static_cast<U64>(std::upper_bound(primes.begin() + j, primes.begin() + d, t / q) - primes.begin()));
                U64 k = pi_count(q);
                three += (z - j) * k - isum(j, z);
                j = z;
            }
        }
        U64 ans = r - 1 - two - three + static_cast<U64>(a);
        pi_cache.emplace(x, ans);
        return ans;
    }
};

struct ExactDinic {
    struct Edge { int to, rev; U64 cap; };
    std::vector<std::vector<Edge>> adj;
    U64 edge_visits = 0;

    explicit ExactDinic(int n) : adj(n) {}

    void add_edge(int u, int v, U64 cap) {
        adj[u].push_back({v, static_cast<int>(adj[v].size()), cap});
        adj[v].push_back({u, static_cast<int>(adj[u].size()) - 1, 0});
    }

    U64 max_flow(int src, int sink, std::vector<int>& level) {
        int n = static_cast<int>(adj.size());
        U64 flow = 0;
        std::vector<int> it(n);
        auto dfs = [&](auto&& self, int u, U64 pushed) -> U64 {
            if (u == sink) return pushed;
            for (int& i = it[u]; i < static_cast<int>(adj[u].size()); ++i) {
                edge_visits++;
                Edge& e = adj[u][i];
                if (e.cap > 0 && level[e.to] == level[u] + 1) {
                    U64 tr = self(self, e.to, std::min(pushed, e.cap));
                    if (tr > 0) {
                        e.cap -= tr;
                        adj[e.to][e.rev].cap += tr;
                        return tr;
                    }
                }
            }
            return 0;
        };
        while (true) {
            level.assign(n, -1);
            std::queue<int> q;
            level[src] = 0;
            q.push(src);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                for (const Edge& e : adj[u]) {
                    edge_visits++;
                    if (e.cap > 0 && level[e.to] < 0) {
                        level[e.to] = level[u] + 1;
                        q.push(e.to);
                    }
                }
            }
            if (level[sink] < 0) break;
            it.assign(n, 0);
            while (U64 f = dfs(dfs, src, std::numeric_limits<U64>::max())) flow += f;
        }
        return flow;
    }
};

} // namespace eft_r75
