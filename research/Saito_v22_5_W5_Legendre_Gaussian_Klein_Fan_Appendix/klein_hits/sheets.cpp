#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using Nat=std::uint64_t;
using Wide=__uint128_t;
Nat root(Nat x){
    Nat r=0,bit=Nat(1)<<62;
    while(bit>x)bit/=4;
    while(bit){
        if(x>=r+bit){x-=r+bit;r=(r/2)+bit;}
        else r/=2;
        bit/=4;
    }
    return r;
}
std::vector<Nat> bank;
bool prime(Nat n){
    if(n<=5||n%2==0||n%3==0)return false;
    for(Nat p:{5,7,11,13,17,19,23,29,31,37,41,43,47}){
        if(n==p)return true;
        if(n%p==0)return false;
    }
    Nat d=n-1,s=__builtin_ctzll(d),p=2,v=1;
    for(d>>=s;d;d/=2){if(d%2)v=Wide(v)*p%n;p=Wide(p)*p%n;}
    if(v!=1 && v!=n-1){
        while(--s && v!=n-1)v=Wide(v)*v%n;
        if(v!=n-1)return false;
    }
    Nat top=root(n);
    for(Nat q:bank){if(q>top)break;if(n%q==0)return false;}
    return true;
}
void write(std::ostream& out,Nat k){
    for(Nat j=0;j<8;++j)out.put(static_cast<char>((k>>(8*j))&255));
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    Nat lim=std::stoull(argv[1]);
    if(!lim||lim>250000)return 3;
    for(Nat p=2;p<=lim+1;++p){
        bool yes=true;
        for(Nat q:bank){if(q*q>p)break;if(p%q==0){yes=false;break;}}
        if(yes)bank.push_back(p);
    }
    std::ofstream out(argv[2],std::ios::binary);
    for(Nat n=1;n<=lim;++n)for(Nat m=0;m<=8;++m){
        Nat a=n+m,s=a*a,l=n*n,h=(n+1)*(n+1)-1;
        for(Nat i=0;i<2;++i){
            Nat hit=0,lo=1,hi=0;
            if(i==1){lo=root((s+l)/3)+1;hi=root((s+h)/3);}
            else if(s>l){
                if(s>h)lo=root((s-h-1)/3)+1;
                hi=root((s-l-1)/3);
            }
            if(a%3)for(Nat k=lo;k<=hi;++k){
                Nat p=(i==0)?s-3*k*k:3*k*k-s;
                if(!prime(p))continue;
                if(!(p>l&&p<=h&&std::gcd(a,k)==1&&p%12==(i==0?1:11)))
                    throw std::runtime_error("signed rail, shell or rank");
                hit=k;break;
            }
            write(out,hit);
        }
    }
    if(!out)return 4;
}
