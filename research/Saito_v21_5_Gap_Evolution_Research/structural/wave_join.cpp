// Lower bounds from the first simultaneous proper-product placement of runs
// of consecutive W-unit rays. Censored source onsets are lower bounds.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
static constexpr std::array<u64,6> lengths{1,2,4,8,16,32};
using Stages = std::array<u64,6>;

std::vector<u64> primes_to(u64 m) {
    std::vector<bool> ok(m+1,true);
    ok[0]=ok[1]=false;
    for (u64 q=2;q<=m/q;++q) if (ok[q])
        for (u64 n=q*q;n<=m;n+=q) ok[n]=false;
    std::vector<u64> ps;
    for (u64 p=2;p<=m;++p) if (ok[p]) ps.push_back(p);
    return ps;
}

int main(int argc, char** argv) {
    if (argc!=4) {std::cerr<<"Usage: wave_join {13|17|19} source_waves max_even_g\n";return 2;}
    const u64 head=std::stoull(argv[1]), waves=std::stoull(argv[2]), maxg=std::stoull(argv[3]);
    if ((head!=13 && head!=17 && head!=19) || waves<1 || waves>2048 || maxg>3000 || maxg%2 || maxg<2) return 2;
    const auto early=primes_to(32);
    u64 w=1;
    for (u64 p:early) if (p<=head) w*=p;
    // One full look-ahead wave suffices because all supported wheels have >32 units.
    const u64 horizon=(waves+1)*w-1;
    u64 root=0; while((root+1)<=horizon/(root+1)) ++root;
    const auto sources=primes_to(root);
    std::vector<bool> proper(horizon/2+1,false); // only odd physical addresses
    for (u64 q:sources) if (q>head)
        for (u64 n=q*q;n<=horizon;n+=2*q) proper[n/2]=true;
    std::vector<bool> unit(w,true);
    for (u64 p:early) if (p<=head)
        for (u64 r=0;r<w;r+=p) unit[r]=false;
    std::vector<u64> residues;
    for (u64 r=1;r<w;r+=2) if (unit[r]) residues.push_back(r);
    const u64 phi=residues.size();
    if (phi<lengths.back()) throw std::logic_error("lack of look-ahead");
    Stages censored{}; censored.fill(waves);
    std::vector<Stages> first(phi,censored);
    u64 run=0;
    for (u64 wave=waves+1;wave-- > 0;) {
        for (u64 i=phi;i-- > 0;) {
            const u64 n=wave*w+residues[i];
            run=proper[n/2] ? run+1 : 0;
            if (wave<waves)
                for (std::size_t k=0;k<lengths.size() && lengths[k]<=run;++k) first[i][k]=wave;
        }
    }
    Stages infinity{}; infinity.fill(UINT64_MAX);
    std::vector<Stages> best(maxg+1,infinity);
    for (std::size_t i=0;early[i]<=head;++i) {
        const u64 g=early[i+1]-early[i];
        if (g<=maxg) for (auto &v:best[g]) v=std::min(v,early[i]);
    }
    // Put two adjacent waves on a single physical coordinate grid.
    auto address=residues;for (u64 r:residues) address.push_back(w+r);
    if (w<=maxg) throw std::logic_error("implementation requires maxg < W");
    for (u64 i=0;i<phi;++i) {
        const u64 left=residues[i];
        Stages minimum{}; minimum.fill(left<=head ? 1 : 0);
        for (u64 j=i+1;address[j]-left<=maxg;++j) {
            const u64 g=address[j]-left;
            const u64 end_wave=j>=phi, right=j%phi;
            u64 tmin=0;
            for (std::size_t k=0;k<lengths.size();++k) {
                tmin=std::max(tmin,minimum[k]); // include every shorter block bound
                u64 t=tmin;
                while ((first[i][0]<waves && t==first[i][0]) ||
                       (first[right][0]<waves && t+end_wave==first[right][0])) ++t;
                best[g][k]=std::min(best[g][k],t*w+left);
                // Add the block ending at j, for gaps ending strictly after j.
                if (j-i>=lengths[k]) {
                    const u64 start=j+1-lengths[k], carry=start>=phi;
                    const u64 a=first[start%phi][k];
                    minimum[k]=std::max(minimum[k],a>carry ? a-carry : 0);
                }
            }
        }
    }
    std::cout<<"g,W,complete_source_waves,source_product_horizon,k_max,floor\n";
    for (u64 g=1;g<=maxg;++g) if (g==1 || g%2==0)
        for (std::size_t k=0;k<lengths.size();++k)
            std::cout<<g<<','<<w<<','<<waves<<','<<horizon<<','<<lengths[k]<<','<<best[g][k]<<'\n';
}
