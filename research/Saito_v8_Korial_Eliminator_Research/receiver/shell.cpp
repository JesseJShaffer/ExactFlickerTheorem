// Factor the physical shell by successive prime strokes, retaining repeated factors.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
constexpr U slots = 65536, scale = 1048576;
struct Phase { U count=0, low=0, high=0; };

void count_shell(U n, U late, const std::vector<U>& table) {
    const U max=std::numeric_limits<U>::max();
    assert(n>=2 && Wide(n)*(Wide(n)+2)<=max && Wide(2)*n*65*scale<=max);
    const U lower=n*n, upper=lower+2*n;
    assert(late>n && (Wide(late)+1)*(Wide(late)+1)>upper);
    const U root=n; // upper=(n+1)^2-1 exactly.
    std::vector<bool> strikes(root+1);
    std::vector<U> left(2*n);
    for(U i=0;i<2*n;++i)left[i]=lower+1+i;
    for(U p=2;p<=root;++p)if(!strikes[p]){
        for(U j=p*p;j<=root;j+=p)strikes[j]=true;
        U first=(lower/p+1)*p;
        for(U x=first;x<=upper;x+=p){
            auto& v=left[x-lower-1];
            assert(v%p==0);
            do{v/=p;}while(v%p==0);
        }
    }
    std::array<std::array<Phase,6>,2> bins{};
    U others=0,primes=0;
    for(U i=0;i<2*n;++i){
        U q=left[i],x=lower+1+i;
        if(q<=late){++others;continue;}
        U j=x/q;assert(j*q==x);
        if(j==1){++primes;continue;}
        assert(lower/j<q && q<=upper/j && q>late);
        U e=63-__builtin_clzll(q),base=U(1)<<e;
        U slot=U(Wide(q)*slots/base)-slots;
        auto& bin=bins[j>2310][j%6];
        ++bin.count;bin.low+=e*scale+table[slot];
        bin.high+=e*scale+table[slot+1]+1;
    }
    std::cout<<"S "<<n<<" "<<late<<" "<<primes<<" "<<others<<"\n";
    for(auto& band:bins){
        for(auto b:band)std::cout<<b.count<<" "<<b.low<<" "<<b.high<<" ";
        std::cout<<"\n";
    }
}

int main(){
    std::vector<U> table(slots+1);
    for(auto& x:table){if(!(std::cin>>x))return 2;}
    assert(table.front()==0 && table.back()==scale);
    U n,z;
    while(std::cin>>n>>z)count_shell(n,z,table);
}
