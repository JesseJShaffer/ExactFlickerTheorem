// Square-cutoff least-factor histogram on odd physical-address bits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include "nibble.hpp"
using i64=long long;
using wide=__int128_t;
constexpr int wheel=30030;
std::vector<int> prime,unit,gaps;
std::vector<uint64_t> reciprocal;
std::vector<bool> isprime;
std::array<int,wheel> jump{},where{};
i64 interval_units(i64 L,i64 U,int w){
    i64 ans=0;
    for(int r=1;r<=w;r++)if(std::gcd(r,w)==1)ans+=(U+w-r)/w-(L+w-r)/w;
    return ans;
}
void init(int n){
    isprime.assign(n+1,true);isprime[0]=isprime[1]=false;
    for(int p=2;p<=n;p++)if(isprime[p]){
        prime.push_back(p);reciprocal.push_back(UINT64_MAX/(unsigned)p+1);
        if(i64(p)*p<=n)for(i64 x=i64(p)*p;x<=n;x+=p)isprime[x]=false;
    }
    for(int j=1;j<wheel;j++)if(std::gcd(j,wheel)==1)unit.push_back(j);
    for(size_t j=0;j<unit.size();j++)gaps.push_back((j+1==unit.size()?wheel+1:unit[j+1])-unit[j]);
    size_t k=0;
    for(int j=0;j<wheel;j++){
        while(k<unit.size() && unit[k]<j)k++;
        jump[j]=(k==unit.size()?wheel+1:unit[k])-j;where[j]=k==unit.size()?0:k;
    }
}
struct Row {i64 C=0,S=0,q=0,tail=0,equal=0,bad=0,least=0;};
bool large_prime(i64 v){
    if(v<(i64)isprime.size())return isprime[v];
    for(int p:prime){if(i64(p)*p>v)return true;if(v%p==0)return false;}
    throw std::runtime_error("factor bank too short");
}
Row compute(int n,int w){
    i64 L=i64(n)*n,U=L+2*n;Row t;
    size_t end=std::upper_bound(prime.begin(),prime.end(),n)-prime.begin();
    std::vector<int> hist(end);
    if(n<=100){
        for(i64 x=L+1;x<=U;x++)if(std::gcd(x,i64(w))==1)
            for(size_t i=0;i<end;i++)if(x%prime[i]==0){hist[i]++;break;}
    }else{
        std::vector<uint64_t> marked((n+63)/64);
        int mod=w;
        for(size_t i=0;i<6;i++){
            int p=prime[i];if(mod%p==0)continue;
            hist[i]=interval_units(L/p,U/p,mod);mod*=p;
        }
        if(mod!=wheel)throw std::runtime_error("wheel composition");
        for(size_t i=6;i<end;i++){
            int p=prime[i];i64 q=(static_cast<__uint128_t>(L)*reciprocal[i])>>64;
            q+=1-(q*p>L);int r=q%wheel,k=where[r];q+=jump[r];
            i64 at=(q*p-L-1)/2;const bool low=wide(p)*p*p<=U;
            int hits=0;
            if(q*p>U)continue;
            while(at<n){
                uint64_t mask=uint64_t(1)<<(at&63);auto &word=marked[at>>6];
                if(!(word&mask)){hits++;if(low)word|=mask;}
                at+=i64(p)*(gaps[k]/2);if(++k==(int)unit.size())k=0;
            }
            hist[i]=hits;
        }
    }
    for(size_t i=0;i<end;i++){t.C+=hist[i];if(wide(prime[i])*prime[i]*prime[i]>U)t.S+=hist[i];}
    if(!t.C)return t;
    for(int i=int(end)-1;i>=0;i--){
        if(10*(t.tail+hist[i])>t.C){t.q=prime[i];t.equal=hist[i];break;}
        t.tail+=hist[i];
    }
    for(auto i=std::upper_bound(prime.begin(),prime.end(),t.q);i!=prime.end()&&wide(*i)*(*i)*(*i)<=U;i++){
        i64 a=*i;if(w%a==0)continue;
        for(auto j=i;j!=prime.end()&&wide(a)*(*j)*(*j)<=U;j++){
            i64 b=*j,ab=a*b;if(w%b==0)continue;
            for(i64 v=std::max(b,L/ab+1);v<=U/ab;v++){
                if(std::gcd(v,i64(w))!=1)continue;
                bool ok=true;
                if(v<b*b)ok=large_prime(v);
                else for(int p:prime){if(p>=b)break;if(v%p==0){ok=false;break;}}
                if(ok){t.bad++;i64 m=ab*v;if(!t.least||m<t.least)t.least=m;}
            }
        }
    }
    return t;
}
std::string run(int n,int w,int mode,int q){
    std::ostringstream o;
    if(mode==3){
        try{nb::check(n,w,q,true);}catch(std::runtime_error const &e){if(std::string(e.what())=="corrupt nibble state")return "REJECT";throw;}throw std::runtime_error("mutation accepted");
    }
    Row t;
    if(mode!=2)t=compute(n,w);
    if((mode==0 && t.C) || mode==2){
        auto b=nb::check(n,w,mode==2?q:t.q);
        if(mode==2)t={b.C,b.S,q,b.tail,b.equal,b.bad,b.least};
        else if(std::array<i64,6>{t.C,t.S,t.tail,t.equal,t.bad,t.least}!=std::array<i64,6>{b.C,b.S,b.tail,b.equal,b.bad,b.least})throw std::runtime_error("independent receivers disagree at "+std::to_string(n));
    }
    o<<t.C<<' '<<t.S<<' '<<t.q<<' '<<t.tail<<' '<<t.equal<<' '<<t.bad<<' '<<t.least;return o.str();
}
int main(int argc,char**argv){
    int bank=std::stoi(argv[1]);init(bank);nb::init(bank);
    int count;while(std::cin>>count){
        std::vector<std::array<int,4>> cells(count);for(auto &x:cells)std::cin>>x[0]>>x[1]>>x[2]>>x[3];
        std::vector<std::string> rows(count);
        #pragma omp parallel for schedule(dynamic)
        for(int i=0;i<count;i++){auto x=cells[i];try{rows[i]=run(x[0],x[1],x[2],x[3]);}catch(std::exception const&e){rows[i]="ERROR "+std::string(e.what());}}
        for(auto const&s:rows)std::cout<<s<<'\n';std::cout.flush();
    }
}
