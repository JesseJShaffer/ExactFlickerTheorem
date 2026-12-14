#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
using I=std::int64_t;
using Big=mpz_class;
// Direct strong base-2 test. A passing number is a provisional candidate only.
bool sprp(const Big& n){
    Big d=n-1,x,base=2;
    U t=mpz_scan1(d.get_mpz_t(),0);d>>=t;
    mpz_powm(x.get_mpz_t(),base.get_mpz_t(),d.get_mpz_t(),n.get_mpz_t());
    if(x==1 || x==n-1)return true;
    for(U j=1;j<t;j++){x=x*x%n;if(x==n-1)return true;if(x==1)return false;}
    return false;
}
int main(){
    Big M,r0;I L,R;std::cin>>M>>r0>>L>>R;std::vector<I> slots;
    I s;while(std::cin>>s)slots.push_back(s);
    constexpr U H=1000000;
    std::vector<unsigned char> a(H+1),b(H+1);std::vector<bool> composite(50001);
    for(U p=2;p<=50000;p++)if(!composite[p]){
        for(U j=p*p;j<=50000;j+=p)composite[j]=true;
        if(mpz_divisible_ui_p(M.get_mpz_t(),p))continue;
        Big inv,P=p;mpz_invert(inv.get_mpz_t(),M.get_mpz_t(),P.get_mpz_t());
        for(int side=0;side<2;side++){
            Big mod=-(r0+(side?R:-L))*inv;U k=mpz_fdiv_ui(mod.get_mpz_t(),p);if(!k)k=p;
            auto& masks=side?b:a;
            for(;k<=H;k+=p)masks[k]++;
        }
    }
    U dual=0,both=0,clean=0,best_retained=0,best_all=0;
    std::array<U,8> hits={};std::array<U,256> joint={};
    for(U k=1;k<=H;k++){
        if(k<=65536){
            if(a[k]>15 || b[k]>15)return 1;
            joint[16*a[k]+b[k]]++;
        }
        if(a[k]||b[k])continue;dual++;
        Big X=r0+M*k;
        if(!sprp(X-L)||!sprp(X+R))continue;
        U wid=(k-1)/125000;hits[wid]++;both++;
        I last=-L;U gp=0;bool interior=false;
        for(I u:slots){
            // Composite quick witnesses only. Base-2 pseudoprimes with a small factor
            // could pass Rust's actual strong test only if none of its tested sources struck.
            Big n=X+u;
            if(!mpz_probab_prime_p(n.get_mpz_t(),15))continue;
            if(!sprp(n))throw std::logic_error("strong prefilter inconsistency");
            gp=std::max<U>(gp,u-last);last=u;interior=true;
        }
        if(!interior)clean++;
        gp=std::max<U>(gp,R-last);
        if(hits[wid]<=64)best_retained=std::max(gp,best_retained);
        best_all=std::max(gp,best_all);
    }
    std::cout<<dual<<" "<<both<<" "<<clean<<" "<<best_retained<<" "<<best_all<<"\n";
    for(U v:joint)std::cout<<v<<" ";std::cout<<"\n";
}
