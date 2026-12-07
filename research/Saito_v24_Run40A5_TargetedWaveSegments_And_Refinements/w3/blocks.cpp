#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using U=std::uint64_t;
using I=std::int64_t;
constexpr U span=4*9699690ULL;
constexpr U lo=9*span,hi=lo+span;
constexpr U blocks[]={6,12,24,48,120,240,720,2310,30030,span};
constexpr U nblock=sizeof(blocks)/sizeof(U);
I choose(I n,I k){if(n<k)return 0;I v=1;for(I j=1;j<=k;++j)v=v*(n-j+1)/j;return v;}
I geode(I a,I b){I r=a+b;return 9*(r?-choose(r-1,5):1)+choose(a,2)*choose(b,2)*(r-5);}
struct Block{
    U idx=0,lower=0,win=0,allwin=0,starts=0,nonempty=0,strictgapblocks=0;
    I num=0,pooled=0;
    void step(U id){if(id!=idx){flush();idx=id;}}
    void add(I value,bool pp){++starts;num+=value;win+=pp;}
    void flush(){U price=num>0?(num+8)/9:0;assert(price<=win);lower+=price;pooled+=num;nonempty+=(starts>0);allwin+=win;strictgapblocks+=(price!=win);starts=0;win=0;num=0;}
};
struct Lane{unsigned rank=0;bool rough=true;};
U indexof(U x){return 2*(x/6)+(x%6==5);}
U physical(U i){return 6*(i/2)+(i%2?5:1);}
int main(){
    constexpr U exts[]={1,5,7,11,13,17,19,23};
    constexpr U ls[]={1,7,13,19,5,11,17,23},rs[]={5,11,17,23,7,13,19,25};
    static_assert(lo%24==0 && span%24==0);
    assert(geode(3,3)==0 && geode(2,2)==-1 && geode(0,0)==9);
    const U top=hi+1;
    U lim=0;while(lim+1<=top/(lim+1))++lim;
    std::vector<bool> unseen(lim+1,true);std::vector<U> bank;
    for(U p=2;p<=lim;++p)if(unseen[p]){bank.push_back(p);if(p<=lim/p)for(U y=p*p;y<=lim;y+=p)unseen[y]=false;}
    Block prices[2][nblock];U nrows[2]={};U n33[2]={};U witness=0;
    for(U low=lo;low<hi;low+=24*8192){
        U end=std::min(hi,low+24*8192),a=low+1,b=end+1,i0=indexof(a);
        std::vector<Lane> S(indexof(b)-i0+1);
        for(U p:bank){
            if(p<=3)continue;if(p>b/p)break;
            U first=std::max(p,(a+p-1)/p),last=b/p;
            U off=first+((1+6-first%6)%6);
            for(U cofactor=off>=2 && off-2>=first?off-2:off;cofactor<=last;){
                U x=p*cofactor;U i=indexof(x)-i0;assert(i<S.size()&&physical(indexof(x))==x);
                U t=x/24,r=x%24,u=x/p,rem=x%p;
                assert(x==24*t+r && x==p*u+rem && !rem && u>=p);
                ++S[i].rank;if(p<=19)S[i].rough=false;
                cofactor+=cofactor%6==1?4:2;
            }
        }
        for(U step=low;step<end;step+=24)for(U k=0;k<8;++k){
            U family=k/4,x=step+ls[k],z=step+rs[k];auto &l=S[indexof(x)-i0],&r=S[indexof(z)-i0];
            U wave_index=(step-lo)/24;
            if(wave_index==0||wave_index==1||wave_index==span/48||
               wave_index==span/24-1||wave_index%123457==117){
                std::cout<<"s "<<family<<' '<<x<<' '<<z<<' '<<l.rank<<' '<<r.rank<<' '<<l.rough<<' '<<r.rough<<'\n';
            }
            if(!l.rough||!r.rough)continue;
            bool good=l.rank==0 && r.rank==0;I n=geode(l.rank,r.rank);nrows[family]++;n33[family]+=(l.rank==3 && r.rank==3);
            for(U j=0;j<nblock;++j){
                auto &price=prices[family][j];U id=(x-lo)/blocks[j];
                price.step(id);price.add(n,good);
            }
            if(witness++<8)std::cout<<"w "<<family<<' '<<x<<' '<<z<<' '<<l.rank<<' '<<r.rank<<'\n';
        }
    }
    for(U f=0;f<2;++f)for(U j=0;j<nblock;++j){
        auto &p=prices[f][j];p.flush();std::cout<<"b "<<f<<' '<<blocks[j]<<' '<<p.lower<<' '<<p.allwin<<' '<<nrows[f]<<' '<<p.nonempty<<' '<<p.strictgapblocks<<' '<<p.pooled<<' '<<n33[f]<<'\n';
    }
}
