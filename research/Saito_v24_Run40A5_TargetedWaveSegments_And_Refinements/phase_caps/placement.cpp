#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=std::uint64_t;
using I=std::uint32_t;
using S=std::int64_t;

I root(I n){
    I lo=0,hi=1+n;
    while(hi-lo>1){I m=(lo+hi)/2;if(m<=n/m)lo=m;else hi=m;}
    return lo;
}
struct Area {U lo,hi;I wheel,head;};
constexpr std::array<I,8> primorial={1,2,6,30,210,2310,30030,510510},last_prime={1,2,3,5,7,11,13,17};
std::array<Area,6> areas(I n) {
    U lo=U(n)*n+1,hi=U(n+1)*(n+1),C=U(n)*(n+1);
    I ix=std::upper_bound(primorial.begin(),primorial.end(),n)-primorial.begin()-1;
    I w=primorial[ix],s=primorial[ix-1],z=last_prime[ix],t=root(n);
    U k=(lo+w-1)/w,sub=(lo+s-1)/s;
    U c=C/w*w;if(C-c>c+w-C)c+=w;
    auto halo=[&](U center,I h){return Area{std::max(lo,center>=h?center-h:0),std::min(hi,center+h+1),w,z};};
    return {{Area{k*w,(k+1)*w,w,z},Area{sub*s,(sub+1)*s,s,last_prime[ix-1]},
        halo(C,2*t),halo(C,4*t),halo(c,2*t),Area{lo,std::min(hi,lo+4*t),w,z}}};
}
struct Hit{I tail,hidden,placed,charged_head,charged_wide;};
Hit place(I n,const Area& a,U origin,const std::vector<I>& bank,const std::vector<I>& head,I stride){
    const I L=a.hi-a.lo,wide=std::min({I(97),L,n});assert(a.head<=wide);
    Hit u{};auto it=std::upper_bound(bank.begin(),bank.end(),L);
    for(;it!=bank.end()&&*it<=n;++it){
        I q=*it;++u.tail;
        if(stride&&u.tail%stride==0){++u.hidden;continue;}
        U co=(a.lo+q-1)/q,m=co*q;
        assert(m>=a.lo && m-a.lo<q);if(m>=a.hi)continue;
        U t=m/a.wheel,r=m%a.wheel;assert(t*a.wheel+r==co*q && m%q==0 && m+q>=a.hi);
        ++u.placed;
        I p=head.at(m-origin);
        u.charged_head+=(p==0||p>a.head);
        u.charged_wide+=(p==0||p>wide);
    }
    u.charged_head+=u.hidden;u.charged_wide+=u.hidden;
    return u;
}
std::vector<I> sieve(I high) {
    std::vector<bool> composite(high+1);
    std::vector<I> ps;
    for(I q=2;q<=high;++q)if(!composite[q]){
        ps.push_back(q);
        if(q<=high/q)for(I x=q*q;x<=high;x+=q)composite[x]=true;
    }
    return ps;
}
void run(I n,const std::vector<I>& bank){
    U lo=U(n)*n+1,hi=U(n+1)*(n+1);
    auto aa=areas(n);I medium=0;
    for(auto a:aa){assert(lo<=a.lo&&a.lo<a.hi&&a.hi<=hi);medium=std::max(medium,I(a.hi-a.lo));}
    medium=std::min(medium,n);
    // The tail evaluator receives only the independently populated head table.
    std::vector<I> heads(2*n),med(2*n);
    for(I q:bank){
        if(q>medium)break;
        for(U x=(lo+q-1)/q*q;x<hi;x+=q){auto i=x-lo;if(!med[i])med[i]=q;}
    }
    for(I q:bank){
        if(q>std::min(n,I(97)))break;
        for(U x=(lo+q-1)/q*q;x<hi;x+=q){auto i=x-lo;if(!heads[i])heads[i]=q;}
    }
    for(I f=0;f<aa.size();++f){
        const Area& a=aa[f];I L=a.hi-a.lo,wide=std::min({n,L,I(97)}),phi=0,phiw=0,R=0;
        for(U x=a.lo;x<a.hi;++x){
            I q=heads[x-lo],d=med[x-lo];
            phi+=(!q||q>a.head);phiw+=(!q||q>wide);R+=(!d||d>L);
        }
        std::cout<<n<<' '<<f<<' '<<a.lo<<' '<<a.hi<<' '<<a.wheel<<' '<<a.head<<' '<<wide<<' '<<phi<<' '<<phiw<<' '<<R;
        for(I hold:{0,8,16}){
            const Hit c=place(n,a,lo,bank,heads,hold);
            assert(c.charged_wide<=c.charged_head && c.charged_head<=c.tail && c.charged_head<=c.placed+c.hidden);
            std::cout<<' '<<c.tail<<' '<<c.hidden<<' '<<c.placed<<' '<<c.charged_head<<' '<<c.charged_wide;
        }
        std::cout<<'\n';
    }
}
int main(){
    const auto bank=sieve(1000000);
    for(I n=2;n<=16384;n++)run(n,bank);
    for(I n=32768;n<=1000000;n*=2)run(n,bank);
    run(1000000,bank);
}
