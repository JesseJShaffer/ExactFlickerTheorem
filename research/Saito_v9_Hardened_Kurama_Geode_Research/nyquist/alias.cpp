#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using I=std::int64_t;
int main(){
    U n,w,v,z;
    while(std::cin>>n>>w>>v>>z){
        U L=n*n,B=L+2*n,max_target=v,prime_bank_max=iroot(v);assert(iroot(max_target)<=prime_bank_max&&Wide(n)*n>Wide(v)*v*v);
        std::vector<bool> deleted(v+1);U h=v;
        for(U p=2;p<=h;++p)if(h%p==0){while(h%p==0)h/=p;for(U r=p;r<=v;r+=p)deleted[r]=true;}
        std::vector<I> sums(v+1);for(U r=1;r<=v;++r)sums[r]=sums[r-1]+!deleted[r];
        I phi=sums[v];auto total=[&](U x){return I(x/v)*phi+sums[x%v];};
        auto discrepancy=[&](U l,U u)->I{return l>u?0:I(v)*(total(u)-total(l-1))-I(u-l+1)*phi;};
        const I weight[]={-2,-1,1,2,1,-1};
        std::array<std::array<std::array<I,6>,4>,2> results{};U carrier_count=0;
        for(U j=2;j<=B/(z+1);++j){
            U bot=std::max(z,L/j)+1,top=B/j;if(bot>top)continue;++carrier_count;
            auto adr=locate(L,j,w,2*v/w);assert(adr.cof==L/j);
            I raw=discrepancy(bot,top);U group=j<=w?0:j<=v?1:j<=2*v?2:3;
            for(int k=0;k<=1;++k){
                U width=k?2*v:w;U lo=(bot+width-1)/width*width,end=(top+1)/width*width;
                I core=end>lo?discrepancy(lo,end-1):0,side=raw-core;
                if(k)assert(!core);
                auto &s=results[k][group];I f=weight[j%6];
                s[0]+=f*raw;s[1]+=f*core;s[2]+=f*side;s[3]+=std::abs(f*core);s[4]+=std::abs(f*side);s[5]++;
            }
        }
        assert(carrier_count>0);
        for(int k=0;k<2;k++)for(int g=0;g<4;g++){
            auto s=results[k][g];assert(s[0]==s[1]+s[2]);
            std::cout<<n<<" "<<(k?2*v:w)<<" "<<g<<" "<<v;
            for(I x:s)std::cout<<" "<<x;std::cout<<"\n";
        }
    }
}
