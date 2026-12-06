// Physical integer square-shell census and directed reciprocal-source prices.
#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

constexpr std::array<U,4> wheels={2310,30030,510510,9699690};
constexpr std::array<U,4> heads={11,13,17,19};
constexpr std::array<U,4> residues={480,5760,92160,1658880};
constexpr unsigned rank_size=17;
constexpr Wide scale=Wide(1)<<80;
struct Cell{std::array<U,rank_size> q{};std::array<U,3> owner{};};
std::string digits(Wide a){
    if(!a)return "0";
    std::string s;
    while(a){s.push_back(char('0'+a%10));a/=10;}
    std::reverse(s.begin(),s.end());return s;
}
void scan(U n){
    U lo=n*n+1,seam=n*n+n,hi=n*n+2*n+1,count=2*n;
    U max_target=hi-1,prime_bank_max=n;
    assert(iroot(max_target)<=prime_bank_max);
    std::vector<bool> marked(n+1);
    std::vector<U> remaining(count);
    std::vector<std::uint32_t> first(count);
    std::vector<unsigned char> rank(count),multiplicity(count);
    std::array<std::array<Wide,8>,4> elo{},ehi{};
    std::array<U,4> source_count{};
    for(unsigned z=0;z<4;++z)elo[z][0]=ehi[z][0]=scale;
    for(U i=0;i<count;++i)remaining[i]=lo+i;
    for(U p=2;p<=n;++p){
        if(marked[p])continue;
        if(p<=n/p)for(U j=p*p;j<=n;j+=p)marked[j]=true;
        for(unsigned z=0;z<4;++z)if(p>heads[z]){
            ++source_count[z];
            for(unsigned k=7;k>0;--k){
                elo[z][k]+=elo[z][k-1]/p;
                ehi[z][k]+=(ehi[z][k-1]+p-1)/p;
            }
        }
        for(U x=std::max(p*p,((lo+p-1)/p)*p);x<hi;x+=p){
            auto a=locate(x,p,6,p);
            assert(a.rem==0&&a.cof>=p);
            U i=x-lo;
            if(!first[i])first[i]=std::uint32_t(p);
            ++rank[i];
            do{remaining[i]/=p;++multiplicity[i];}while(remaining[i]%p==0);
        }
    }
    for(unsigned z=0;z<4;++z){
        U w=wheels[z],a=std::min(hi,((lo+w-1)/w)*w),b=std::max(a,(hi/w)*w);
        assert(lo<=a&&a<=b&&b<=hi&&(b-a)%w==0);
        U tile0=lo/w,tile_count=(hi-1)/w-tile0+1,carrier_count=0;
        std::vector<std::array<Cell,4>> tiles(tile_count);
        std::array<std::array<std::array<Cell,2>,3>,2> regions{};
        for(U i=0;i<count;++i){
            if(first[i]&&first[i]<=heads[z])continue;
            U x=lo+i;
            unsigned r=rank[i],nf=multiplicity[i]+(remaining[i]>1);
            assert(x%2&&x!=seam&&r<rank_size&&r<=nf);
            auto a0=locate(x,w,6,w/6);
            assert(a0.cof==x/w);
            unsigned half=x>seam,chi=x%4==3,part=x<a?0:x<b?1:2;
            Cell *targets[2]={&regions[half][part][chi],&tiles[x/w-tile0][2*half+chi]};
            for(Cell* c:targets){
                ++c->q[r];
                if(r){c->owner[0]+=r-1;++c->owner[nf==2?2:1];assert(nf>=2);}
                else assert(nf==1);
            }
            ++carrier_count;
        }
        assert(carrier_count>0);
        // The moving-tail condition is recorded for every head without requiring an empty range.
        bool moving=Wide(n)*n>Wide(w)*w*w;
        std::cout<<"HEADER "<<n<<" "<<w<<" "<<heads[z]<<" "<<residues[z]<<" "<<lo<<" "<<hi<<" "<<a<<" "<<b<<" "<<carrier_count<<" "<<source_count[z]<<" "<<moving<<"\n";
        for(unsigned k=0;k<8;++k)std::cout<<"PRICE "<<k<<" "<<digits(elo[z][k])<<" "<<digits(ehi[z][k])<<"\n";
        for(unsigned half=0;half<2;++half)for(unsigned part=0;part<3;++part)for(unsigned chi=0;chi<2;++chi){
            const Cell& c=regions[half][part][chi];
            U hits=0;for(unsigned r=0;r<rank_size;++r)hits+=r*c.q[r];
            assert(hits==c.owner[0]+c.owner[1]+c.owner[2]);
            std::cout<<"CELL "<<half<<" "<<part<<" "<<chi;
            for(U q:c.q)std::cout<<" "<<q;
            for(U q:c.owner)std::cout<<" "<<q;
            std::cout<<"\n";
        }
        for(U t=0;t<tile_count;++t){
            U left=std::max(lo,(tile0+t)*w),right=std::min(hi,(tile0+t+1)*w);
            assert(left<right);
            std::cout<<"TILE "<<tile0+t<<" "<<left<<" "<<right;
            for(const auto& c:tiles[t])for(U q:c.q)std::cout<<" "<<q;
            std::cout<<"\n";
        }
        std::cout<<"END\n";
    }
}
int main(){for(U n:{1000000,1000001,6000000,6000001})scan(n);}
