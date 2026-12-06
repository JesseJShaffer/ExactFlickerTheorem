// Exact two-arm proper-source census on the original physical endpoint grid.
#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using I=std::int64_t;
constexpr U BASE=37785032;
constexpr int DEPTH=8, RANK=20;
std::array<std::array<I,DEPTH>,RANK> choose{};
struct Cell {
    std::array<I,6> omc{}; // window, lower primes, upper primes, misses, CC, witnesses
    std::array<I,RANK> q{};
    std::array<I,DEPTH> moments{};
    std::array<std::array<I,DEPTH>,DEPTH> mixed{};
    std::array<I,3> split{};
    void add(U a,U b,int ra,int rb,U oa,U ob,const std::vector<U>& owner){
        bool pa=oa==0,pb=ob==0;int r=ra+rb;assert(r<RANK);
        ++omc[0];omc[1]+=pa;omc[2]+=pb;omc[3]+=pa&&!pb;
        omc[4]+=!pa&&!pb;omc[5]+=pa&&pb;++q[r];
        assert((r==0)==(pa&&pb));
        for(int k=0;k<DEPTH;k++)moments[k]+=choose[r][k];
        for(int i=0;i<DEPTH;i++)for(int j=0;j+i<DEPTH;j++)mixed[i][j]+=choose[ra][i]*choose[rb][j];
        split[0]+=r-int(!pa)-int(!pb);
        if(!pa){bool co=owner[(a/oa)/2]==0;split[co?2:1]++;}
        if(!pb){bool co=owner[(b/ob)/2]==0;split[co?2:1]++;}
    }
    void check()const {
        assert(omc[1]==omc[5]+omc[3]);
        assert(omc[5]==omc[1]+omc[2]-omc[0]+omc[4]);
        assert(q[0]==omc[5]);I count=0;for(I n:q)count+=n;assert(count==omc[0]);
        assert(split[0]+split[1]+split[2]==moments[1]);
        for(int k=0;k<DEPTH;k++){I v=0;for(int i=0;i<=k;i++)v+=mixed[i][k-i];assert(v==moments[k]);}
    }
};
template<class A>void numbers(const A& a){std::cout<<'[';bool first=true;for(const auto& x:a){if(!first)std::cout<<',';first=false;std::cout<<x;}std::cout<<']';}
I geode(const Cell& c,int d){I t=d*(d+1)/2,v=0;for(int k=0;k<=d-2;k++)v+=(k%2?-t:t)*c.moments[k];v+=(d%2?t-1:1-t)*c.moments[d-1];v+=(d%2?-1:1)*(d*(d-1)/2)*c.moments[d];return v;}
void show(const Cell& c,bool details=true){
    c.check();std::cout<<"{\"evidence_class\":\"complete_census\",\"OMC6\":";numbers(c.omc);
    std::cout<<",\"Q\":";numbers(c.q);std::cout<<",\"M\":";numbers(c.moments);
    std::cout<<",\"owner_split\":";numbers(c.split);std::cout<<",\"geode_numerators\":[";
    for(int d: {3,5,7}){if(d!=3)std::cout<<',';I f=geode(c,d);assert(f<=I(d*(d+1)/2)*c.q[0]);std::cout<<f;}
    std::cout<<']';
    if(details){std::cout<<",\"bivariate_moments\":[";for(int i=0;i<DEPTH;i++){if(i)std::cout<<',';numbers(c.mixed[i]);}std::cout<<']';}
    std::cout<<'}';
}
int main(){
    for(int r=0;r<RANK;r++){choose[r][0]=1;for(int k=1;k<DEPTH;k++)choose[r][k]=(k>r?0:choose[r][k-1]*(r-k+1)/k);}
    U max_target=BASE+2,prime_bank_max=iroot(max_target)+100;
    std::vector<unsigned char> flags(prime_bank_max+1),rank(max_target/2+1);
    std::vector<U> owner(max_target/2+1),primes;
    for(U p=2;p<=prime_bank_max;p++)if(!flags[p]){primes.push_back(p);if(p<=prime_bank_max/p)for(U j=p*p;j<=prime_bank_max;j+=p)flags[j]=1;}
    prime_bank_max=primes.back();assert(iroot(max_target)<=prime_bank_max);
    U strokes=0,zero_checks=0;
    for(U p:primes){if(p==2)continue;if(p>max_target/p)break;
        for(U x=p*p;x<=max_target;x+=2*p){
            locate(x,p,6,p);++strokes;++rank[x/2];if(!owner[x/2])owner[x/2]=p;
            if(x+2<=max_target){assert((x+2)%p!=0);++zero_checks;}
        }
    }
    std::cout<<"{\"evidence_class\":\"complete_census\",\"max_target\":"<<max_target
       <<",\"prime_bank_max\":"<<prime_bank_max<<",\"proper_source_strokes\":"<<strokes
       <<",\"step2_odd_source_zero_persistence_checks\":"<<zero_checks<<",\"frames\":[";
    bool firstframe=true;
    for(U e: {BASE,BASE+2})for(U wheel: {U(30030),U(510510)}){
        U head=(wheel==30030?13:17),M=e/2;Cell native,shadow,seed_repair;std::array<Cell,2> chiral{};
        U nt=(M+wheel-1)/wheel;std::vector<Cell> tiles(nt);std::vector<std::array<I,6>> native_tiles(nt);
        std::array<I,4> adjacent{};U shared=0;std::array<I,12> rails{};
        for(U a=3;a<M;a+=2){
            U b=e-a;locate(a,wheel,6,wheel/6);locate(b,wheel,6,wheel/6);
            U oa=owner[a/2],ob=owner[b/2];int ra=rank[a/2],rb=rank[b/2];
            native.add(a,b,ra,rb,oa,ob,owner);
            auto& n=native_tiles[a/wheel];bool pa=oa==0,pb=ob==0;
            ++n[0];n[1]+=pa;n[2]+=pb;n[3]+=pa&&!pb;n[4]+=!pa&&!pb;n[5]+=pa&&pb;
            if((oa&&oa<=head)||(ob&&ob<=head))continue;
            shadow.add(a,b,ra,rb,oa,ob,owner);chiral[a%4==1?0:1].add(a,b,ra,rb,oa,ob,owner);
            if(a<=head||b<=head)seed_repair.add(a,b,ra,rb,oa,ob,owner);
            tiles[a/wheel].add(a,b,ra,rb,oa,ob,owner);++rails[a%12];
            if(e==BASE){U c=b+2,oc=owner[c/2];locate(c,wheel,6,wheel/6);
                if(oc&&oc<=head)continue;
                ++shared;adjacent[(pa&&pb?2:0)+(pa&&oc==0?1:0)]++;
                if(ob&&oc)assert(ob!=oc);
            }
        }
        U carrier_count=shadow.omc[0];assert(carrier_count>0);assert(native.omc[5]==shadow.q[0]);
        if(!firstframe)std::cout<<',';firstframe=false;
        std::cout<<"{\"evidence_class\":\"complete_census\",\"E\":"<<e<<",\"W\":"<<wheel
          <<",\"head\":"<<head<<",\"axis\":\"physical_m\",\"carrier_count\":"<<carrier_count
          <<",\"native\":";show(native,false);std::cout<<",\"shadow\":";show(shadow);
        std::cout<<",\"head_policy\":\"proper_square_onset_with_prime_seeds_retained\",\"head_prime_seed_repair\":";show(seed_repair);
        std::cout<<",\"chiral_plus_minus\":[";show(chiral[0]);std::cout<<',';show(chiral[1]);std::cout<<']';
        std::cout<<",\"mod12_rail_counts\":";numbers(rails);
        std::cout<<",\"complete_grid_tiles\":"<<M/wheel<<",\"terminal_physical_span\":"<<M%wheel
          <<",\"first_tile_excluded_integers\":[0,1,2],\"tiles\":[";
        for(U j=0;j<nt;j++){if(j)std::cout<<',';std::cout<<"{\"evidence_class\":\"complete_census\",\"tile\":"<<j<<",\"lo\":"<<std::max(U(3),j*wheel)
          <<",\"hi_exclusive\":"<<std::min(M,(j+1)*wheel)<<",\"native_OMC6\":";numbers(native_tiles[j]);
          std::cout<<",\"shadow\":";show(tiles[j],false);std::cout<<'}';}
        std::cout<<"],\"adjacent_shared_count\":"<<shared<<",\"adjacent_00_01_10_11\":";numbers(adjacent);std::cout<<'}';
    }
    std::cout<<"],\"twin_frames\":[";
    bool ft=true;
    for(U wheel: {U(30030),U(510510)}){
        U head=wheel==30030?13:17;Cell native,shadow;std::array<Cell,2> chiral{};
        for(U a=3;a<BASE/2;a+=2){U b=a+2;locate(a,wheel,6,wheel/6);locate(b,wheel,6,wheel/6);
            U oa=owner[a/2],ob=owner[b/2];int ra=rank[a/2],rb=rank[b/2];native.add(a,b,ra,rb,oa,ob,owner);
            if((oa&&oa<=head)||(ob&&ob<=head))continue;
            shadow.add(a,b,ra,rb,oa,ob,owner);chiral[a%4==1?0:1].add(a,b,ra,rb,oa,ob,owner);
        }
        assert(shadow.omc[0]>0&&native.q[0]==shadow.q[0]);if(!ft)std::cout<<',';ft=false;
        std::cout<<"{\"evidence_class\":\"complete_census\",\"W\":"<<wheel<<",\"a_low\":3,\"a_hi_exclusive\":"<<BASE/2<<",\"native\":";
        show(native,false);std::cout<<",\"shadow\":";show(shadow);std::cout<<",\"chiral_plus_minus\":[";show(chiral[0]);std::cout<<',';show(chiral[1]);std::cout<<"]}";
    }
    std::cout<<"]}\n";
}
