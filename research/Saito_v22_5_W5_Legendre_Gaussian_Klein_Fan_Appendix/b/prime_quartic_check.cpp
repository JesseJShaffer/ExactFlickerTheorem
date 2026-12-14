// Independent prime count in the two odd residue classes modulo four.
// Boundary quotient rows replace direct enumeration of physical m.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using u64=uint64_t;
using Pair=std::array<u64,2>;
Pair count(unsigned N){
    u64 X=u64(N)*N+2*N,root=N;
    std::vector<u64> values;
    for(u64 i=1;i<=X;){u64 y=X/i;values.push_back(y);i=X/y+1;}
    auto id=[&](u64 y)->size_t{return y>root?X/y-1:values.size()-y;};
    std::vector<Pair> count;
    for(u64 y:values){assert(values[id(y)]==y);count.push_back({(y+3)/4-1,(y+1)/4});}
    for(u64 p=3;p<=root;p+=2){
        Pair before=count[id(p-1)],at=count[id(p)];if(at==before)continue;
        unsigned toggle=(p%4==3);u64 p2=p*p;
        for(size_t i=0;i<values.size() && values[i]>=p2;i++){
            Pair quot=count[id(values[i]/p)];
            for(unsigned s=0;s<2;s++)count[i][s]-=quot[s^toggle]-before[s^toggle];
        }
    }
    return count[0];
}
int main(){
    for(unsigned N=1;N<=16;N++){
        Pair direct{};
        for(unsigned i=3;i<=N*N+2*N;i+=2){bool prime=true;for(unsigned d=3;d<=i/d;d+=2)if(i%d==0){prime=false;break;}if(prime)++direct[i%4==3];}
        assert(count(N)==direct);
    }
    for(unsigned N:{10000,100000,250000}){auto v=count(N);std::cout<<N<<' '<<v[0]<<' '<<v[1]<<'\n';}
}
