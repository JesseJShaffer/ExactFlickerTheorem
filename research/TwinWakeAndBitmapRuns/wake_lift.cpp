// Exact two-promotion reduction. Python supplies the frozen-bank primes.
// No enumeration of the 217,929,355,875 open centres at the last stage.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using Mask = std::uint64_t;
using Slot = std::int64_t;
constexpr int width = 256;
using Slice = std::array<Mask, 2 * width>;
using Table = std::array<std::array<Slot, width>, width>;
struct Counts { Table pair{}; Slot resonant = 0; };
int first, second;
Slice live1, live2;
std::vector<unsigned char> gaps;

bool pulse(Slot p, Slot x) {
    assert(x > 0);
    return x/p != (x-1)/p;
}
bool clear(int p, Slot k) {
    return !pulse(p, 6*k-1) && !pulse(p, 6*k+1);
}
Slice masks(int p) {
    Slice result{};
    for (int d = -width; d < width; ++d)
        for (int k = 0; k < p; ++k)
            if (clear(p, p*width+k+d)) result[width+d] |= Mask(1) << k;
    return result;
}
// A rectangle consists of centre phases still waiting for their first surviving neighbour.
// At each step its complement splits disjointly by the first prime that struck.
template<int dir>
void visit(Counts &out, Slot c, Slot i, int delta, Mask a, Mask b, int left) {
    while (a && b) {
        if constexpr (dir == 1) {
            delta += gaps[i];
            if (++i == Slot(gaps.size())) i = 0;
        } else {
            if (!i) i = gaps.size();
            delta += gaps[--i];
        }
        assert(delta < width);
        const Mask x = a & live1[width+dir*delta], y = b & live2[width+dir*delta];
        if (x && y) {
            if constexpr (dir == -1) visit<1>(out,c,c,0,x,y,delta);
            else {
                const int hits = std::popcount(x)*std::popcount(y);
                out.pair[left][delta] += hits;
                if (second == 37 && left >= 40 && delta >= 48) {
                    for (Mask z = x; z; z &= z-1) {
                        const Mask bit = z & -z;
                        int l = 0, r = 0;
                        Slot j = c;
                        do {
                            if (!j) j = gaps.size();
                            l += gaps[--j];
                        } while (!(live1[width-l] & bit));
                        j = c;
                        do {
                            r += gaps[j];
                            if (++j == Slot(gaps.size())) j = 0;
                        } while (!(live1[width+r] & bit));
                        if (l < left && r < delta && !(live2[width-l] & y) &&
                            !(live2[width+r] & y)) out.resonant += std::popcount(y);
                    }
                }
            }
        }
        if (a != x) visit<dir>(out,c,i,delta,a^x,b,left);
        a = x;
        b ^= y;
    }
}

int main() {
    int p;
    std::vector<int> bank;
    while (std::cin >> p) bank.push_back(p);
    assert(bank.size() >= 3 && bank.back() <= 37);
    second = bank.back(); bank.pop_back();
    first = bank.back(); bank.pop_back();
    Slot W = 1;
    std::vector<Slot> slots{1};
    for (int q : bank) {
        if (q == bank.back()) {
            gaps.reserve(slots.size()*(q-2));
            Slot start = 0, prev = 0;
            for (int t = 0; t < q; ++t) for (Slot r : slots) {
                const Slot k = W*t+r;
                if (!clear(q,k)) continue;
                if (!start) start = k;
                else { assert(k-prev < width); gaps.push_back(k-prev); }
                prev = k;
            }
            assert(start+q*W-prev < width);
            gaps.push_back(start+q*W-prev);
            assert(gaps.size() == slots.size()*(q-2));
        } else {
            std::vector<Slot> next;
            next.reserve(slots.size()*(q-2));
            for (int t = 0; t < q; ++t) for (Slot r : slots)
                if (clear(q,W*t+r)) next.push_back(W*t+r);
            assert(next.size() == slots.size()*(q-2));
            slots.swap(next);
        }
        W *= q;
    }
    // A complete wave lift visits each paired phase once. Any slot translates the same grid.
    std::vector<Mask> seen(first);
    for (int j = 0; j < first*second; ++j) {
        auto &row = seen[(j*W)%first];
        const Mask bit = Mask(1) << ((j*W)%second);
        assert(!(row & bit)); row |= bit;
    }
    live1 = masks(first); live2 = masks(second);
    Counts result;
    #pragma omp parallel num_threads(4)
    {
        Counts tile;
        #pragma omp for schedule(static)
        for (Slot i = 0; i < Slot(gaps.size()); ++i)
            visit<-1>(tile,i,i,0,live1[width],live2[width],0);
        #pragma omp critical
        {
            result.resonant += tile.resonant;
            for (int a=1; a<width; ++a) for (int b=1; b<width; ++b)
                result.pair[a][b] += tile.pair[a][b];
        }
    }
    std::cout << W*first*second << ' ' << gaps.size() << ' ' << result.resonant << '\n';
    for (int a=1; a<width; ++a) for (int b=1; b<width; ++b)
        if (result.pair[a][b]) std::cout << a << ' ' << b << ' ' << result.pair[a][b] << '\n';
}
