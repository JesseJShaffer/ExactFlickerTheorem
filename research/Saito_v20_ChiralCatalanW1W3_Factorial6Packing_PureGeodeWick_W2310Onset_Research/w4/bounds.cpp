// Only wheel-coprime divisor frequencies whose full physical period fits.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using U=uint64_t;
struct Source {
    U n,w,L,H,Upp,max_period=0;
    std::vector<U> pref;
    Source(U a,U b):n(a),w(b),L(n*n),H(2*n),Upp(L+H),pref(w+1){
        for(U j=1;j<=w;j++)pref[j]=pref[j-1]+(std::gcd(j,w)==1);
    }
    U rank(U x){return (x/w)*pref[w]+pref[x%w];}
    U count(U d){
        assert(d*w<=H && std::gcd(d,w)==1);max_period=std::max(max_period,d*w);
        for(U x:{L,Upp})assert((x/w)*w+x%w==(x/d)*d+x%d);
        return rank(Upp/d)-rank(L/d);
    }
};
int main(){
    U n,w;
    while(std::cin>>n>>w){
        Source s(n,w); U A=s.count(1),Q=s.H/w,z=1;
        while((z+1)*(z+1)*(z+1)<=s.Upp)++z;
        std::vector<U> primes; U limit=1;while((limit+1)*(limit+1)<=Q)++limit;
        for(U k=3;k<=std::min(z,limit);k+=2){
            if(w%k==0)continue;
            bool ok=true;for(U t=3;t*t<=k;t+=2)if(k%t==0){ok=false;break;}
            if(ok)primes.push_back(k);
        }
        int64_t S1=0,S2=0,S3=0,S4=0,bon2=0,geo2=0,bon4=0,geo4=0; bool valid4=true;
        for(size_t j=0;j<primes.size();j++){
            U p=primes[j];S1+=s.count(p);
            for(size_t i=0;i<j;i++)S2+=s.count(p*primes[i]);
            bon2=std::max(bon2,S1-S2);
            // floor of the rational rough upper gives ceil of its complement
            geo2=std::max(geo2,(2*S1-S2+2)/3);
            if(j>=3 && p*primes[j-1]*primes[j-2]*primes[j-3]>Q)valid4=false;
            if(j==2 && p*primes[1]*primes[0]>Q)valid4=false;
            if(valid4){
                for(size_t i=0;i<j;i++)for(size_t k=0;k<i;k++){
                    S3+=s.count(p*primes[i]*primes[k]);
                    for(size_t f=0;f<k;f++) S4+=s.count(p*primes[i]*primes[k]*primes[f]);
                }
                bon4=std::max(bon4,S1-S2+S3-S4);
                geo4=std::max(geo4,(10*S1-10*S2+9*S3-6*S4+9)/10);
            }
        }
        // Extend the degree-two screen to its sharp pair-product cutoff.
        // A single new prime whose largest predecessor times it fits is admissible.
        if(!primes.empty()){
            for(U p=primes.back()+2;p<=std::min(z,Q/primes.back());p+=2){
                if(w%p==0)continue;
                bool ok=true;for(U t=3;t*t<=p;t+=2)if(p%t==0){ok=false;break;}
                if(!ok)continue;
                S1+=s.count(p);for(U q:primes)S2+=s.count(p*q);
                bon2=std::max(bon2,S1-S2);geo2=std::max(geo2,(2*S1-S2+2)/3);
                primes.push_back(p);
            }
        }
        std::cout<<n<<" "<<w<<" "<<A<<" "<<bon2<<" "<<geo2<<" "<<bon4<<" "<<geo4<<" "<<s.max_period<<"\n";
    }
}
