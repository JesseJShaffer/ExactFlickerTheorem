// Conditional pronic probabilities via the roots of t(t+1)+j mod q.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using u32=uint32_t;using i32=int32_t;using u64=uint64_t;
u32 root(u32 n){u32 a=0,b=n+1;while(b-a>1){u32 x=(a+b)/2;if(x<=n/x)a=x;else b=x;}return a;}
int symbol(int x,u32 p){
    int sign=1;
    if(x<0){x=-x;if((p&3)==3)sign=-sign;}
    u32 a=x,b=p;
    while(a){
        unsigned e=__builtin_ctz(a);a>>=e;
        if((e&1) && ((b&7)==3 || (b&7)==5))sign=-sign;
        if((a&b&3)==3)sign=-sign;
        u32 r=b%a;b=a;a=r;
    }
    return b==1?sign:0;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    u32 n=std::strtoul(argv[1],nullptr,10);assert(n>=128 && n<=1000000);
    std::vector<bool> composite(n+1);std::vector<u32> primes;
    for(u32 p=2;p<=n;p++)if(!composite[p]){primes.push_back(p);if(p<=n/p)for(u32 k=p*p;k<=n;k+=p)composite[k]=true;}
    const u32 half=2*root(n),width=half*2+1,heads[]={97,251,997,root(root(n))};const u64 c=u64(n)*(n+1);
    std::vector<std::pair<int,u32>> offsets;
    for(i32 j=-i32(half);j<=i32(half);++j){
        u64 m=c+j;u32 smallest=1001;
        for(u32 p:primes){if(p>std::min(997u,width))break;if(m%p==0){smallest=p;break;}}
        u32 mask=0;for(int k=0;k<4;++k)if(smallest>std::min(width,heads[k]))mask|=1<<k;
        if(mask)offsets.push_back({1-4*j,mask});
    }
    FILE* f=std::fopen(argv[2],"wb");if(!f)return 2;
    for(u32 q:primes)if(q>width){
        std::array<u32,5> row{q,0,0,0,0};
        for(auto [disc,mask]:offsets){int roots=1+symbol(disc,q);for(int k=0;k<4;++k)if(mask>>k&1)row[k+1]+=roots;}
        for(int k=1;k<5;++k)assert(row[k]<=q);
        if(fwrite(row.data(),sizeof(u32),5,f)!=5)return 3;
    }
    return std::fclose(f);
}
