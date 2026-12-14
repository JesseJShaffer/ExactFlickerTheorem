#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
using Pair=std::array<U,2>;
Pair candidates(U v){return {(v+3)/4-1,(v+1)/4};}
int main(int argc,char**argv){
    for(int arg=1;arg<argc;++arg){
        U n=std::stoull(argv[arg]),top=n*n+2*n;
        if(n<2||n>1000000)return 2;
        std::vector<Pair> small(n+1),big(n+1);
        for(U i=1;i<=n;++i){small[i]=candidates(i);big[i]=candidates(top/i);}
        std::vector<U> odd;
        for(U p=3;p<=n;p+=2) {
            if(small[p]==small[p-1])continue;
            odd.push_back(p);U swap=p%4==3;
            Pair prior=small[p-1];
            U p2=p*p;
            for(U i=1,end=std::min(n,top/p2);i<=end;++i){
                U d=i*p;Pair sub=d<=n?big[d]:small[top/d];
                for(U r=0;r<2;++r)big[i][r]-=sub[r^swap]-prior[r^swap];
            }
            for(U v=n;v>=p2;--v){
                Pair sub=small[v/p];
                for(U r=0;r<2;++r)small[v][r]-=sub[r^swap]-prior[r^swap];
            }
        }
        Pair sums{};
        for(U p:odd){U r=p%4==3;sums[r]+=big[p][r]-small[p][r];}
        // p<q excludes every removed diagonal p², and N=1 contains no such semiprimes.
        std::cout<<n<<","<<sums[0]<<","<<sums[1]<<"\n";
    }
}
