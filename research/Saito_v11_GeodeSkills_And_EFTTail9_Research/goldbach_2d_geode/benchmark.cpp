// New observables only: the supplied two-million benchmark and its adjacent frame.
#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using I=std::int64_t;
constexpr U BASE=2000000,WHEEL=30030,HEAD=13;
constexpr int DEPTH=8,RANK=20;
std::array<std::array<I,DEPTH>,RANK> choose{};
std::vector<unsigned char> rank_of;
std::vector<U> owner;
struct Cell {
    std::array<I,6> omc{};
    std::array<I,RANK> q{};
    std::array<I,DEPTH> moments{};
    std::array<std::array<I,DEPTH>,DEPTH> mixed{};
    std::array<I,3> split{};
    void add(U a,U b){
        U oa=owner[a/2],ob=owner[b/2];int ra=rank_of[a/2],rb=rank_of[b/2],r=ra+rb;
        bool pa=oa==0,pb=ob==0;assert(r<RANK);
        ++omc[0];omc[1]+=pa;omc[2]+=pb;omc[3]+=pa&&!pb;
        omc[4]+=!pa&&!pb;omc[5]+=pa&&pb;++q[r];
        assert((r==0)==(pa&&pb));
        for(int k=0;k<DEPTH;k++)moments[k]+=choose[r][k];
        for(int i=0;i<DEPTH;i++)for(int j=0;i+j<DEPTH;j++)mixed[i][j]+=choose[ra][i]*choose[rb][j];
        split[0]+=r-int(!pa)-int(!pb);
        if(!pa){assert(oa*oa<=a);bool co=owner[(a/oa)/2]==0;split[co?2:1]++;}
        if(!pb){assert(ob*ob<=b);bool co=owner[(b/ob)/2]==0;split[co?2:1]++;}
    }
    std::array<I,3> scores()const{
        const auto& x=mixed;
        I p3=10*x[0][0]-10*(x[1][0]+x[0][1])+7*(x[2][0]+x[0][2])+9*x[1][1]
              -3*(x[3][0]+x[0][3])-5*(x[2][1]+x[1][2]);
        I p5=0,p7=0;
        for(int k=0;k<=7;k++){I sign=k%2?-1:1;p7+=16*sign*moments[k];if(k<=5)p5+=9*sign*moments[k];}
        p5+=-x[2][2]+3*x[3][2]+3*x[2][3];
        p7+=-x[3][3]+4*x[4][3]+4*x[3][4];
        return {p3,p5,p7};
    }
    void check()const{
        assert(omc[1]==omc[5]+omc[3]);assert(omc[5]==omc[1]+omc[2]-omc[0]+omc[4]);
        assert(q[0]==omc[5]);I n=0;for(I v:q)n+=v;assert(n==omc[0]);
        assert(split[0]+split[1]+split[2]==moments[1]);
        for(int k=0;k<DEPTH;k++){I v=0;for(int i=0;i<=k;i++)v+=mixed[i][k-i];assert(v==moments[k]);}
        auto f=scores();assert(f[0]<=10*q[0]&&f[1]<=9*q[0]&&f[2]<=16*q[0]);
    }
};
template<class A>void numbers(const A& a){std::cout<<'[';bool first=true;for(const auto& x:a){if(!first)std::cout<<',';first=false;std::cout<<x;}std::cout<<']';}
void show(const Cell& c){
    c.check();std::cout<<"{\"evidence_class\":\"complete_census\",\"OMC6\":";numbers(c.omc);
    std::cout<<",\"Q\":";numbers(c.q);std::cout<<",\"M\":";numbers(c.moments);
    std::cout<<",\"owner_split\":";numbers(c.split);std::cout<<",\"nonadditive_numerators\":";numbers(c.scores());
    std::cout<<",\"bivariate_moments\":[";for(int i=0;i<DEPTH;i++){if(i)std::cout<<',';numbers(c.mixed[i]);}std::cout<<"]}";
}
bool head_clear(U a){return owner[a/2]==0||owner[a/2]>HEAD;}
bool raw_clear(U a,U b){for(U p: {U(2),U(3),U(5),U(7),U(11),U(13)})if(a%p==0||b%p==0)return false;return true;}
void frame(U e,U lo,U hi,bool twins){
    Cell native,shadow,seeds,units;std::array<Cell,2> chiral{};std::array<I,12> rails{};
    std::vector<std::array<U,6>> seed_rows;
    U width=hi-lo,nfull=width/WHEEL,sliver=width%WHEEL;
    std::vector<Cell> blocks(nfull+(sliver?1:0));std::vector<U> raw(blocks.size());
    U expected=1;for(U p: {U(2),U(3),U(5),U(7),U(11),U(13)})expected*=p-((twins?(p==2):(e%p==0))?1:2);
    std::array<I,4> adjacent{};U shared=0;
    for(U a=(lo|1);a<hi;a+=2){
        U b=twins?a+2:e-a;locate(a,WHEEL,6,WHEEL/6);locate(b,WHEEL,6,WHEEL/6);
        native.add(a,b);U block=(a-lo)/WHEEL;
        if(raw_clear(a,b))++raw[block];
        if(!head_clear(a)||!head_clear(b))continue;
        shadow.add(a,b);chiral[a%4==1?0:1].add(a,b);blocks[block].add(a,b);rails[a%12]++;
        if(a<=HEAD||b<=HEAD){seeds.add(a,b);seed_rows.push_back({a,b,rank_of[a/2],rank_of[b/2],owner[a/2],owner[b/2]});}
        else units.add(a,b);
        if(!twins&&e==BASE&&head_clear(b+2)){
            locate(b+2,WHEEL,6,WHEEL/6);++shared;
            bool pa=owner[a/2]==0,pb=owner[b/2]==0,pc=owner[(b+2)/2]==0;
            adjacent[(pa&&pb?2:0)+(pa&&pc?1:0)]++;
            if(!pb&&!pc)assert(owner[b/2]!=owner[(b+2)/2]);
        }
    }
    assert(native.q[0]==shadow.q[0]);
    for(U k=0;k<nfull;k++)assert(raw[k]==expected);
    U rawsum=0;for(U n:raw)rawsum+=n;assert(rawsum+seeds.omc[0]==U(shadow.omc[0]));
    std::cout<<"{\"evidence_class\":\"complete_census\",\"kind\":\""<<(twins?"twins":"goldbach")
      <<"\",\"E\":"<<e<<",\"W\":"<<WHEEL<<",\"head\":"<<HEAD<<",\"axis\":\"physical_m\",\"lo\":"<<lo<<",\"hi_exclusive\":"<<hi
      <<",\"head_policy\":\"proper_square_onset_with_prime_seeds_retained\",\"native\":";show(native);
    std::cout<<",\"shadow\":";show(shadow);std::cout<<",\"head_prime_seed_repair\":";show(seeds);
    std::cout<<",\"strict_unit_shadow\":";show(units);
    std::cout<<",\"seed_address_rank_owner_rows\":[";for(U k=0;k<seed_rows.size();k++){if(k)std::cout<<',';numbers(seed_rows[k]);}std::cout<<']';
    std::cout<<",\"chiral_plus_minus\":[";show(chiral[0]);std::cout<<',';show(chiral[1]);std::cout<<']';
    std::cout<<",\"mod12_rail_counts\":";numbers(rails);
    std::cout<<",\"phase_anchored_geometry\":{\"evidence_class\":\"complete_census\",\"axis\":\"physical_m\",\"lo\":"<<lo
      <<",\"hi_exclusive\":"<<hi<<",\"W\":"<<WHEEL<<",\"width\":"<<width<<",\"phase\":"<<lo%WHEEL
      <<",\"complete_periods\":"<<nfull<<",\"complete_end_exclusive\":"<<lo+nfull*WHEEL<<",\"residual_sliver\":"<<sliver
      <<",\"raw_bilateral_units_per_period\":"<<expected<<",\"raw_complete_period_discrepancy\":0},\"blocks\":[";
    for(U k=0;k<blocks.size();k++){
        if(k)std::cout<<',';
        std::cout<<"{\"evidence_class\":\"complete_census\",\"lo\":"<<lo+k*WHEEL<<",\"hi_exclusive\":"<<std::min(hi,lo+(k+1)*WHEEL)
          <<",\"raw_bilateral_units\":"<<raw[k]<<",\"shadow\":";show(blocks[k]);std::cout<<'}';
    }
    std::cout<<"],\"adjacent_shared_count\":"<<shared<<",\"adjacent_00_01_10_11\":";numbers(adjacent);std::cout<<'}';
}
int main(){
    for(int r=0;r<RANK;r++){choose[r][0]=1;for(int k=1;k<DEPTH;k++)choose[r][k]=(k>r?0:choose[r][k-1]*(r-k+1)/k);}
    U max_target=BASE+2,prime_bank_max=iroot(max_target)+100;
    std::vector<unsigned char> flags(prime_bank_max+1);std::vector<U> primes;
    for(U p=2;p<=prime_bank_max;p++)if(!flags[p]){primes.push_back(p);if(p<=prime_bank_max/p)for(U j=p*p;j<=prime_bank_max;j+=p)flags[j]=1;}
    prime_bank_max=primes.back();assert(iroot(max_target)<=prime_bank_max);
    rank_of.resize(max_target/2+1);owner.resize(max_target/2+1);
    U strokes=0,zero_checks=0;
    for(U p:primes){if(p==2)continue;if(p>max_target/p)break;
        for(U x=p*p;x<=max_target;x+=2*p){
            locate(x,p,6,p);++strokes;++rank_of[x/2];if(!owner[x/2])owner[x/2]=p;
            if(x+2<=max_target){assert((x+2)%p!=0);++zero_checks;}
        }
    }
    std::cout<<"{\"evidence_class\":\"complete_census\",\"max_target\":"<<max_target<<",\"prime_bank_max\":"<<prime_bank_max
      <<",\"proper_source_strokes\":"<<strokes<<",\"step2_odd_source_zero_persistence_checks\":"<<zero_checks<<",\"frames\":[";
    frame(BASE,3,BASE/2,false);std::cout<<',';frame(BASE+2,3,(BASE+2)/2,false);std::cout<<',';
    frame(0,1036800,BASE-2,true);std::cout<<"]}\n";
}
