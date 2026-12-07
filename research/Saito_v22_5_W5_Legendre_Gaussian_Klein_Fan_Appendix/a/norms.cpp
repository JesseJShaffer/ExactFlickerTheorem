// Physical signed Gaussian and quadratic rays. Squares, coordinates, and wall arithmetic are integral.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using U=std::uint64_t;
using P=__uint128_t;
constexpr U maxShell=250000;
U root(U n){
    if(!n)return 0;
    U v=U(1)<<((65-__builtin_clzll(n))/2);
    for(;;){U t=(v+n/v)/2;if(t>=v)return v;v=t;}
}
std::vector<U> bank;
U attempted=0,trialCertified=0,negativeMR=0,smallDebits=0;
U power(U a,U k,U n){
    U v=1;
    while(k){if(k%2)v=P(v)*a%n;a=P(a)*a%n;k/=2;}
    return v;
}
bool strongTwo(U n){
    U d=n-1,s=__builtin_ctzll(d);d>>=s;
    U v=power(2,d,n);if(v==1||v==n-1)return true;
    for(U k=1;k<s;++k){v=P(v)*v%n;if(v==n-1)return true;}
    return false;
}
bool provenPrime(U n){
    ++attempted;if(n<2)return false;
    for(U p:std::array<U,15>{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}){
        if(n==p){++trialCertified;return true;}
        if(n%p==0){++smallDebits;return false;}
    }
    if(!strongTwo(n)){++negativeMR;return false;}
    const U top=root(n);
    for(U q:bank){if(q>top)break;if(n%q==0)return false;}
    ++trialCertified;return true;
}
void writeU(std::ofstream& f,U v){
    for(U i=0;i<8;++i)f.put(static_cast<char>((v>>(8*i))&255));
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    const U limit=std::stoull(argv[1]);if(!limit||limit>maxShell)return 2;
    std::vector<bool> marked(limit+2);for(U p=2;p<=limit+1;++p)if(!marked[p]){
        bank.push_back(p);
        if(p<=(limit+1)/p)for(U j=p*p;j<=limit+1;j+=p)marked[j]=true;
    }
    std::vector<U> independent;
    for(U p=2;p<=limit+1;++p){
        bool ok=true;for(U q:independent){if(q*q>p)break;if(p%q==0){ok=false;break;}}
        if(ok)independent.push_back(p);
    }
    if(bank!=independent)throw std::logic_error("square-cutoff prefix failure");
    std::ofstream out(argv[2],std::ios::binary);
    if(!out)throw std::runtime_error("binary output");
    for(U n=1;n<=limit;++n){
        const U l=n*n,h=(n+1)*(n+1)-1;
        for(U d=1;d<=3;++d){
            U any=0,primitive=0;
            for(U j=0;j<=8 && !(any&&primitive);++j){
                // Reflection preserves the signed N-j norm and gcd via abs(a).
                U a=n>=j?n-j:j-n,squared=a*a;
                if(squared>h)continue;
                if(d>1 && a%d==0 && l>=d)continue;
                U kmin=squared>l?1:root((l-squared)/d)+1,kmax=root((h-squared)/d);
                for(U k=kmin;k<=kmax;++k){
                    const U p=squared+d*k*k;
                    if(!provenPrime(p))continue;
                    if(!(l<p&&p<h+1&&std::gcd(a,k)==1))throw std::logic_error("shell/primitive check");
                    const U code=((j+1)<<32)|k;
                    if(!any)any=code;
                    if(p%2){primitive=code;break;}
                }
            }
            writeU(out,any);writeU(out,primitive);
        }
    }
    std::cout<<limit<<" "<<attempted<<" "<<trialCertified<<" "<<negativeMR<<" "<<smallDebits<<"\n";
    if(!out)return 3;
}
