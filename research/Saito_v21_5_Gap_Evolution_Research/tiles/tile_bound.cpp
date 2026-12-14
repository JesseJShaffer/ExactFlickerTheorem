// Physical quotient products are accumulated only as aggregate tile debits.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using U = std::uint64_t;

std::vector<U> primes_through(U n) {
    std::vector<bool> possible(n + 1, true);
    std::vector<U> primes;
    for (U p = 2; p <= n; ++p) {
        if (!possible[p]) continue;
        primes.push_back(p);
        if (p <= n / p)
            for (U k = p*p; k <= n; k += p) possible[k] = false;
    }
    return primes;
}
int main(int argc, char** argv) {
    if(argc != 6) throw std::runtime_error("tile_bound H z cell stride max_width");
    const U H=std::stoull(argv[1]), z=std::stoull(argv[2]), cell=std::stoull(argv[3]),
            stride=std::stoull(argv[4]), max_g=std::stoull(argv[5]);
    if (H<64 || H>(U(1)<<28) || z<2 || z>H/2 || !stride || !cell || cell%stride || cell>H || max_g>=H)
        throw std::runtime_error("invalid geometry");
    U root=1;
    while (root+1<=H/(root+1)) ++root;
    auto primes=primes_through(std::max(z,root));
    // Candidates include the head primes themselves. 'rough' is used for cofactors.
    std::vector<unsigned char> rough(H+1,1);
    rough[0]=rough[1]=0;
    for (U p:primes) {
        if (p>z) break;
        for(U k=p;k<=H;k+=p) rough[k]=0;
    }
    std::vector<U> debits(H/stride+1,0);
    U tail_events=0;
    for(U q:primes) {
        if(q<=z || q>root) continue;
        for(U k=q;k<=H/q;++k) if(rough[k]) {
            ++debits[(q*k)/stride];
            ++tail_events;
        }
    }
    for(U p:primes) if(p<=z) rough[p]=1;
    std::vector<U> prefixes(debits.size()+1,0);
    for(U i=0;i<debits.size();++i) prefixes[i+1]=prefixes[i]+debits[i];
    const U inf=H+1;
    std::vector<U> end_at(H+1,inf), slots;
    slots.reserve(cell);
    U certificates=0, full_tiles=0;
    for(U left=0;left+cell-1<=H;left+=stride) {
        const U cap=prefixes[(left+cell)/stride]-prefixes[left/stride];
        slots.clear();
        for(U n=left;n<left+cell;++n) if(rough[n]) slots.push_back(n);
        ++full_tiles;
        for(U i=0;i+cap<slots.size();++i) {
            end_at[slots[i]]=std::min(end_at[slots[i]],slots[i+cap]);
            ++certificates;
        }
    }
    // For each head-admissible pair test all forced intervals strictly inside.
    std::vector<U> earliest(max_g+1,inf);
    U upper=inf, max_width=0;
    for(U p=H;p>=2;--p) {
        if(rough[p]) {
            const U distance=std::min(upper,H)-p;
            max_width=std::max(max_width,distance);
            for(U g=2;g<=std::min(max_g,distance);g+=2)
                if(rough[p+g]) earliest[g]=p;
            if(p==2 && max_g>=1 && distance>=1) earliest[1]=2;
        }
        upper=std::min(upper,end_at[p]);
    }
    std::cout<<"H,z,cell,stride,full_tiles,tail_events,certificate_intervals,upper_gap_completed\n"
             <<H<<','<<z<<','<<cell<<','<<stride<<','<<full_tiles<<','<<tail_events<<','
             <<certificates<<','<<max_width<<"\ng,floor,first_relaxation_start_or_0\n";
    for(U g=1;g<=max_g;++g) if (g==1 || g%2==0) {
        const U search_bound=H-g+1;
        const U floor=std::min(earliest[g],search_bound);
        std::cout<<g<<','<<floor<<','<<(earliest[g]==inf?0:earliest[g])<<'\n';
    }
}
