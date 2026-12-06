#include "species.hpp"
// Independent physical post-census, including the full native j>=2 ledger.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;
using I=std::uint32_t;
using Bins=std::array<std::array<U,3>,12>;
constexpr U slots=65536,scale=1<<20;
std::array<U,slots+1> book;
U root(U x){U r=0;for(U i=U(1)<<31;i;i>>=1){U v=r|i;if(v<=x/v)r=v;}return r;}
void address(U m,U d,U q,U A){
    U w=m/A,r=m%A,t=w/d,s=w%d;
    assert(m==A*w+r&&m==d*q&&m==(A*d)*t+A*s+r);
}
std::array<U,2> price(U v){
    U e=63-__builtin_clzll(v),i=((__uint128_t(v)*slots)>>e)-slots;
    return {e*scale+book[i],book[i+1]-book[i]+1};
}
void charge(Bins& vals,U j,std::array<U,2> b){
    auto& a=vals[j%12];++a[0];a[1]+=b[0];a[2]+=b[1];
}
std::vector<I> source_bank(U max){
    // Bertrand supplies a sentinel in (max, 2*max), but grow in small blocks.
    U end=max+1024;
    for(;;){
        std::vector<bool> struck(end/2+1,false);
        std::vector<I> all{2};
        for(U p=3;p<=end;p+=2)if(!struck[p/2]){
            all.push_back(I(p));
            if(p>=max)return all;
            if(p<=end/p)for(U v=p*p;v<=end;v+=2*p)struck[v/2]=true;
        }
        end+=1024;
    }
}
void show_bins(char c,U i,const Bins& tab){
    std::cout<<c<<" "<<i;
    for(auto& v:tab)for(auto x:v)std::cout<<" "<<x;
    std::cout<<"\n";
}
struct SmallFactor{I p,e;};
struct Factors{
    std::array<SmallFactor,16> a;
    unsigned size=0;
    void push(U p,U e){assert(size<a.size()); assert(p<(U(1)<<32));a[size++]={I(p),I(e)};}
};
struct Triple {
    U w,raw=0; std::array<U,3> classes{};std::array<U,9> cells{};Bins bins{};
    std::vector<U> owners;
    explicit Triple(U cutoff,U maxq):w(cutoff),owners(maxq+1){}
};
void raw(U n,U z,const std::vector<U>& cut,const std::vector<I>& primes){
    U L=n*n,hi=L+2*n,maxq=root(hi/(cut[0]+1));
    std::vector<Triple> led;for(U w:cut)led.emplace_back(w,maxq);
    std::vector<std::array<U,3>> removed(cut.size()-1);
    std::vector<U> rem,divs;std::vector<Factors> factor;
    for(U q:primes){
        if(q<=cut[0])continue;
        if(q>maxq)break;
        const U lo=L/q+1,end=hi/q+1;
        rem.resize(end-lo);factor.resize(end-lo);
        for(U i=0;i<end-lo;++i){rem[i]=lo+i;factor[i].size=0;}
        // Factor t=j*b in the actual q-slice of the physical shell.
        for(U p:primes){
            if(p*p>=end)break;
            for(U t=((lo+p-1)/p)*p;t<end;t+=p){
                U i=t-lo,expo=0;do{rem[i]/=p;++expo;}while(rem[i]%p==0);
                factor[i].push(p,expo);
            }
        }
        for(U i=0;i<rem.size();++i){
            U t=lo+i,m=q*t;
            const U maxb=t/(cut.front()+1);
            // Any residual exceeding this cap must be in j, never in b.
            if(rem[i]>1 && rem[i]<=maxb)factor[i].push(rem[i],1);
            divs.clear();divs.push_back(1);
            for(unsigned k=0;k<factor[i].size;++k){
                auto [p,e]=factor[i].a[k];auto prev=divs.size();
                for(unsigned ex=1,pow=p;ex<=e; ++ex){
                    for(unsigned j=0;j<prev;++j){U v=divs[j]*pow;if(v<=maxb)divs.push_back(v);}
                    if(ex==e||pow>maxb/p)break;
                    pow*=p;
                }
            }
            for(U b:divs)if(b>=q){
                U j=t/b,v=q*b;
                if(v<=z)continue;
                assert(j>cut.front());address(m,q,j*b,6);
                U lp=b;
                for(unsigned k=0;k<factor[i].size;++k){U p=factor[i].a[k].p;if(b%p==0){lp=p;break;}}
                unsigned kind=lp==b?2:lp<q?0:1;
                U owner=std::min(q,lp);auto cost=price(v);
                for(unsigned k=0;k<led.size();++k){
                    auto& row=led[k];if(j<=row.w||q<=row.w)break;
                    ++row.raw;++row.classes[kind];++row.owners[owner];
                    ++row.cells[3*(m<L+n?0:m==L+n?1:2)+(v%2==0?0:v%4==1?1:2)];
                    charge(row.bins,j,cost);
                    if(k+1<led.size() && (j<=cut[k+1]||q<=cut[k+1]))
                        ++removed[k][(j<=cut[k+1]&&q<=cut[k+1])?2:(j<=cut[k+1]?0:1)];
                }
            }
        }
    }
    for(unsigned i=0;i<led.size();++i){
        auto& l=led[i];assert(l.raw>0);
        std::cout<<"R "<<l.w<<" "<<l.raw;for(U v:l.classes)std::cout<<" "<<v;
        for(U v:l.cells){std::cout<<" "<<v;}
        std::cout<<"\n";
        show_bins('B',l.w,l.bins);
        std::cout<<"O "<<l.w;
        for(U j=2;j<l.owners.size();++j)if(l.owners[j])std::cout<<" "<<j<<" "<<l.owners[j];
        std::cout<<"\n";
        if(i<removed.size()){
            auto a=removed[i];assert(l.raw==led[i+1].raw+a[0]+a[1]+a[2]);
            std::cout<<"D "<<l.w<<" "<<a[0]<<" "<<a[1]<<" "<<a[2]<<"\n";
        }
    }
}
// Independent classification using explicit prime pairs and square multiples.
void verify_species(const std::vector<unsigned char>& tags,const std::vector<I>& primes){
    U limit=tags.size()-1;
    std::vector<unsigned char> check(tags.size(),3);
    for(unsigned i=0;i<primes.size();++i){
        U p=primes[i];if(p>limit)break;
        check[p]=0;
        if(p*p>limit)continue;
        for(unsigned j=i+1;j<primes.size();++j){
            U v=p*primes[j];if(v>limit)break;check[v]=1;
        }
        for(U j=p*p;j<=limit;j+=p*p)check[j]=2;
    }
    assert(check==tags);
}
void run(U n,U z,U anchor,const std::vector<I>& prime){
    U L=n*n,hi=L+2*n;
    assert(root(hi)==n&&prime.back()>=n&&z>n);
    const std::vector<U> cuts=anchor==20000000?std::vector<U>{30030,60060,65536}:std::vector<U>{60060,120120};
    // Disjoint wings partition the full fixed j>=2 receiver. j=1 is separate.
    std::vector<Bins> wings(cuts.size()+1);Bins full{},seeds{};
    std::vector<std::array<U,9>> chir(cuts.size()+1);
    std::array<U,9> all_chir{};
    auto kind=species(hi/(z+1));verify_species(kind,prime);std::vector<std::array<U,48>> strata(cuts.size()+1);
    constexpr U slab=1500000;
    for(U left=L+1;left<=hi;left+=slab){
        U end=std::min(hi+1,left+slab);
        std::vector<U> rr(end-left);
        for(U m=left;m<end;++m)rr[m-left]=m;
        for(U p:prime){if(p*p>hi)break;
            for(U m=(left+p-1)/p*p;m<end;m+=p){
                auto& v=rr[m-left];do{v/=p;}while(v%p==0);
            }
        }
        for(U i=0;i<rr.size();++i){
            U q=rr[i];if(q<=z)continue;
            U m=left+i,j=m/q;address(m,q,j,6);auto v=price(q);
            if(j==1){charge(seeds,j,v);continue;}
            auto k=std::lower_bound(cuts.begin(),cuts.end(),j)-cuts.begin();
            unsigned ch=3*(m<L+n?0:m==L+n?1:2)+(m%2==0?0:m%4==1?1:2);
            ++strata[k][12*kind[j]+j%12];charge(wings[k],j,v);charge(full,j,v);++chir[k][ch];++all_chir[ch];
        }
    }
    std::cout<<"S "<<n<<" "<<anchor<<" "<<prime.back()<<"\n";
    show_bins('T',0,full);show_bins('P',1,seeds);
    for(unsigned i=0;i<wings.size();++i){show_bins('W',i,wings[i]);std::cout<<"C "<<i;
        for(U v:chir[i]){std::cout<<" "<<v;}std::cout<<"\n";}
    for(size_t k=0;k<strata.size();++k){std::cout<<"G "<<k;for(auto x:strata[k])std::cout<<" "<<x;std::cout<<"\n";}
    raw(n,z,cuts,prime);
}
int main(){
    for(U& e:book)std::cin>>e;
    U required;std::cin>>required;auto primes=source_bank(required);
    U n,z,a;while(std::cin>>n>>z>>a)run(n,z,a,primes);
}
