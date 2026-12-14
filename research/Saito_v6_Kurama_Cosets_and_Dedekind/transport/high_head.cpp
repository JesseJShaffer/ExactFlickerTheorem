// Exact five-window validation at larger scale. This is a measured head.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I=std::int64_t;
using U=std::uint64_t;
using Wide=__int128_t;
constexpr I S=10000000;
struct B { I lo=0, hi=0; };
I fit(Wide x){assert(x>=0 && x<=INT64_MAX);return I(x);}
I root(I x){I lo=0,hi=1;while(hi<=x/hi)hi*=2;while(hi-lo>1){I m=(hi+lo)/2; if(m<=x/m)lo=m;else hi=m;}return lo;}
std::array<B,1025> table;
B tick(I q){
    int e=63-__builtin_clzll(q);I one=I(1)<<e,k=q*1024/one,r=q*1024-k*one,den=k*one;
    return {e*table[1024].lo+table[k-1024].lo+I(Wide(r)*S/den)*2047/2048,
            e*table[1024].hi+table[k-1024].hi+I((Wide(r)*S+den-1)/den)};
}
int main(){
    for(auto& b:table)if(!(std::cin>>b.lo>>b.hi))return 1;
    std::vector<I> ns;I n;
    while(std::cin>>n)ns.push_back(n);
    assert(!ns.empty());
    I nmax=*std::max_element(ns.begin(),ns.end());
    assert(nmax>0 && nmax<20000000);
    I max_target=fit(Wide(nmax)*(nmax+2))/2;
    I prime_bank_max=root(max_target);assert(root(max_target)<=prime_bank_max);
    std::vector<bool> composite(prime_bank_max+1);std::vector<int> ps;
    for(I p=3;p<=prime_bank_max;p+=2)if(!composite[p]){
        ps.push_back(p);
        if(p<=prime_bank_max/p)for(I k=p*p;k<=prime_bank_max;k+=2*p) composite[k]=true;
    }
    assert(std::is_sorted(ns.begin(),ns.end()));
    std::vector<std::array<B,5>> results(ns.size());
    constexpr I block=1<<20;
    std::vector<unsigned char> bad(block);
    for(size_t start=0;start<ns.size();){
        size_t stop=start+1;
        while(stop<ns.size() && ns[stop]==ns[stop-1]+1)++stop;
        for(I j=2;j<=6;++j){
            I begin=(ns[start]*ns[start]/j+1)|1;
            I hi=ns[stop-1]*(ns[stop-1]+2)/j;
            size_t index=start;
            for(I lo=begin;lo<=hi;lo+=2*block){
                I end=std::min(hi,lo+2*block-2),size=(end-lo)/2+1;
                std::fill(bad.begin(),bad.begin()+size,0);
                for(I p:ps){if(p*p>end)break;
                    I first=(lo+p-1)/p;if(!(first&1))++first;
                    I off=(std::max(first*p,p*p)-lo)/2;
                    for(;off<size;off+=p)bad[off]=1;
                }
                for(I k=0;k<size;++k)if(!bad[k]){
                    I q=lo+2*k,m=j*q;
                    while(index+1<stop && m>ns[index]*(ns[index]+2))++index;
                    // q>j is a prime, so j*q cannot be an omitted integer square.
                    assert(m>ns[index]*ns[index] && m<=ns[index]*(ns[index]+2));
                    B w=tick(q);auto &b=results[index][j-2];
                    b.lo=fit(Wide(b.lo)+w.lo);b.hi=fit(Wide(b.hi)+w.hi);
                }
            }
        }
        start=stop;
    }
    for(size_t i=0;i<ns.size();++i){
        std::cout<<ns[i];
        for(auto b:results[i])std::cout<<' '<<b.lo<<' '<<b.hi;
        std::cout<<'\n';
    }
}
