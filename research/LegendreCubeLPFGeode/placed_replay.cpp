// Inputs are generated stages and the requested slices only. All counts are derived here.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using I = std::int64_t;
using std::vector;

// #171 extendBankLead. Old sources are frozen through each square extension.
vector<int> bank_to(I limit) {
    vector<int> bank{2};
    for (I lead = 2; lead < limit;) {
        const I top = std::min(limit, lead * lead);
        vector<unsigned char> clear(top-lead, 1);
        for (I d : bank) {
            if (d*d > top) break;
            for (I u = std::max(d, lead/d + 1); u <= top/d; ++u)
                clear[d*u-lead-1] = 0;
        }
        for (I i = lead+1; i <= top; ++i)
            if (clear[i-lead-1]) bank.push_back(int(i));
        lead = top;
    }
    return bank;
}

struct Slot {
    int link = -1;
    unsigned char rank = 0;
    bool occupied = false;
};
struct Totals {
    I raw = 0, prime_b = 0, diagonal = 0, high = 0;
    std::array<I,5> ranks{};
};

int main() {
    I limit;
    if (!(std::cin >> limit)) return 1;
    assert(2 <= limit && limit < 20000000);
    const auto bank = bank_to(limit);
    vector<unsigned char> prime(limit+1);
    for (I p : bank) prime[p] = 1;
    I W, q, z, y, lo, hi, sample;
    while (std::cin >> W >> q >> z >> y >> lo >> hi >> sample) {
        assert(210 <= W && W <= 510510 && 1 <= lo && lo <= hi && hi <= 500000000);
        assert(q <= y && y <= z && z <= 60000);
        assert(2*W < (z+1)*(y+1) && (y+1)*(y+1) <= limit);
        assert((hi+2)*W-1 < (z+1)*(y+1)*(y+1)*(y+1));
        assert((hi+2)*W-1 < (limit+1)*(limit+1));
        vector<unsigned char> unit(W, 1);
        I product = 1;
        for (I d : bank) {
            if (d >= q) break;
            product *= d;
            for (I r = 0; r < W; r += d) unit[r] = 0;
        }
        assert(product == W && prime[q]);
        // Overlap one physical wave across chunks, emitting each start exactly once.
        for (I first = lo; first <= hi;) {
            const I last = std::min(hi, first + 3500000/W - 1);
            const I L = first*W, U = (last+2)*W-1;
            vector<Slot> board(U-L+1);
            vector<std::pair<int,int>> links;
            vector<Totals> counts(last-first+1);
            // b_W(r) first. Each early source strikes a placed slot once at every depth.
            // Keep distinct support, including every eligible a, in the physical row.
            for (I d : bank) {
                if (d < q) continue;
                if (d*d > U) break;
                const I top = U/d;
                for (I u = std::max(d, (L-1)/d+1); u <= top; ++u) {
                    const I x = d*u, r = x%W;
                    if (!unit[r]) continue;
                    Slot &cell = board[x-L];
                    cell.occupied = true;
                    if (d <= y) {
                        ++cell.rank;
                        continue;
                    }
                    if (d <= z) {
                        links.emplace_back(int(d),cell.link);
                        cell.link = int(links.size()-1);
                        continue;
                    }
                    const I p = d;
                    if (u < 2*p || u < (y+1)*(y+1) || cell.link < 0) continue;
                    const I wave = x/W;
                    for (int k = cell.link; k >= 0; k = links[k].second) {
                        const I a = links[k].first;
                        if (a*a > u) continue;
                        const I pa = p*a;
                        assert(2*W < pa && p > z && a > y);
                        // #010 / #163. Test both clips containing this physical address.
                        for (I t = std::max(first,wave-1); t <= std::min(last,wave); ++t) {
                            const I top_x = (t+2)*W-1;
                            const I g = top_x/a, digit = g%p, b = g/p;
                            const I rem = top_x%a + a*digit;
                            assert(rem == top_x%pa && rem < 2*W && top_x-rem == x);
                            assert(b == top_x/pa && b == u/a && a*b == u);
                            assert((t*W+pa-1)/pa == b && b >= a && b >= (2*p+a-1)/a);
                            assert(unit[b%W] && b < (y+1)*(y+1) && p <= top_x/(a*a));
                            // p,a > y, so all small strikes on x belong to b.
                            assert(cell.rank < 5 && prime[b] == (cell.rank == 0));
                            auto &c = counts[t-first];
                            if (t == sample && c.prime_b == 0 && prime[b])
                                std::cout << "example " << W << ' ' << wave << ' ' << r << ' ' << x
                                          << ' ' << p << ' ' << u << ' ' << a << ' ' << b
                                          << ' ' << g << ' ' << top_x%a << ' ' << digit << ' ' << rem << '\n';
                            ++c.raw;
                            ++c.ranks[cell.rank];
                            c.prime_b += prime[b];
                            c.diagonal += a == b;
                            c.high = std::max(c.high,b);
                        }
                    }
                }
            }
            // The #171 proper-source horizon is complete for every unit slot on the board.
            I previous = 0;
            for (I wave = first; wave <= last+1; ++wave) {
                I pure = 0;
                for (I r = 1; r < W; ++r)
                    pure += unit[r] && !board[(wave-first)*W+r].occupied;
                if (wave > first) {
                    const auto &c = counts[wave-first-1];
                    // EFT-OFF control. One rounded-up count per geometrically possible pair.
                    const I end = (wave+1)*W-1;
                    const auto start = std::upper_bound(bank.begin(), bank.end(), int(z));
                    auto stop = start;
                    I left = z, right = limit+1;
                    while (right-left > 1) {
                        const I m = (left+right)/2;
                        if (2*m*m <= end) left = m;
                        else right = m;
                    }
                    I pairs = 0;
                    for (auto it = std::upper_bound(bank.begin(), bank.end(), int(y)); it != start; ++it) {
                        const I a = *it;
                        const I bound = std::min(left, end/(a*a));
                        if (bound <= z) break;
                        stop = std::upper_bound(start, bank.end(), int(bound));
                        pairs += stop-start;
                    }
                    std::cout << "block " << W << ' ' << wave-1 << ' ' << previous+pure << ' '
                              << pairs << ' ' << c.raw << ' ' << c.prime_b << ' ' << c.diagonal << ' ' << c.high;
                    for (I v : c.ranks) std::cout << ' ' << v;
                    std::cout << '\n';
                }
                previous = pure;
            }
            first = last+1;
        }
    }
    assert(std::cin.eof());
}
