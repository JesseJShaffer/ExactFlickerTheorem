#pragma once
// Fresh reconstruction on the physical grid. Each mark has both endpoint signatures.
#include <cstdio>
#include <cassert>
#include <algorithm>
#include <vector>
#include <cstdint>
#include <array>
#include <numeric>
#ifdef NDEBUG
#error require_checks
#endif

using Z = std::int64_t;
using std::vector;
bool pulse(Z d, Z x) {return x/d != (x-1)/d;}
vector<int> generate(int n) {
    if (n<2) return {};
    int k=1;
    for (; (k+1LL)*(k+1)<=n; ++k) {}
    auto seed=generate(k), labels=seed;
    for (int j=k+1; j<=n; ++j) {
        bool free=true;
        for (int p:seed) {
            if (Z(p)*p>j) break;
            if (pulse(p,j)) { free=false; break; }
        }
        if (free) labels.push_back(j);
    }
    return labels;
}
