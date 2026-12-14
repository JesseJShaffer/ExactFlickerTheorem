#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <vector>

constexpr U E0=42*9699690ULL,A=30030,Glo=1291712,Ghi=2583424;
enum Species {outside,paid_pair,distinct3,lower_repeat,upper_repeat,cube,p4,earlier,pa};
int main(){
    U emax=E0+10, lower=E0/2, hi=emax/2, first=iroot(emax)+1;
    U max_target=emax, prime_bank_max=iroot(emax);
    assert(iroot(max_target)<=prime_bank_max);
    std::vector<bool> struck(prime_bank_max+1), composite(emax/2+1);
    std::vector<unsigned> primes,band;
    for(U p=2;p<=prime_bank_max;++p)if(!struck[p]){
        primes.push_back(p);
        if(149<p&&p<=298)band.push_back(p);
        for(U v=p*p;v<=prime_bank_max;v+=p)struck[v]=true;
        if(p%2)for(U v=p*p;v<=emax;v+=2*p)composite[v/2]=true;
    }
    assert(band.size()==27 && first==20184);
    std::vector<unsigned> firstFactor(Ghi+1);
    for(U p:primes){
        if(p*p>Ghi)break;
        for(U x=p*p;x<=Ghi;x+=p)if(!firstFactor[x])firstFactor[x]=p;
    }
    std::vector<unsigned char> code((emax-lower)/2+1),owner(code.size()),hasRaw(code.size());
    using Key=std::array<int,8>;
    std::map<Key,U> counts,joins;
    std::map<int,std::array<U,5>> examples;
    const U lo=lower+1,top=emax-first;
    for(unsigned iq=0;iq<band.size();++iq){
        U q=band[iq];U bot=std::max(Glo+1,(lo+q-1)/q),end=std::min(Ghi,top/q);
        assert(Ghi<q*q*q);
        for(U g=bot|1;g<=end;g+=2){
            U u=q*g,ix=(u-lo)/2,r=firstFactor[g],s=0;auto address=locate(u,q,A,q);assert(address.cof==g&&!address.rem);
            int cls=paid_pair;
            if(r&&r<q)cls=earlier;
            else if(r){
                s=g/r;assert(q<=r&&r<=s&&s<q*q&&r<q*q);
                assert((!firstFactor[r])&&(!firstFactor[s])&&Wide(q)*r*s==u);
                cls=q==r?(r==s?cube:lower_repeat):(r==s?upper_repeat:distinct3);
            }
            hasRaw[ix]=1;
            if(cls!=earlier){assert(!code[ix]);code[ix]=cls;owner[ix]=iq+1;}
            for(unsigned f=0;f<6;++f){
                U E=E0+2*f,a=E-u;
                if(u>E-first || a>E/2 || composite[a/2])continue;
                auto other=locate(a,q,A,q);assert(other.rem==E%q);
                U n=iroot(u),seam=n*(n+1);
                int half=u<seam?0:u==seam?1:2;
                ++counts[{int(f),int(q),cls,int(a%4),int(u%4),int(a%12),int(E%12),half}];
                if(!examples.count(cls))examples[cls]={a,u,q,r,s};
            }
        }
    }
    U carrier_count=0;
    for(U a=first|1;a<=hi;a+=2)if(!composite[a/2]){
        int prev=-1,oq=-1;
        for(int f=0;f<6;++f){
            U E=E0+2*f,u=E-a;int cls=outside,q=0;
            if(a<=E/2){
                U ix=(u-lo)/2;cls=code[ix];
                if(cls)q=band[owner[ix]-1];else if(!composite[u/2])cls=pa;
                else if(hasRaw[ix])cls=earlier;
                ++carrier_count;
            }
            if(f&&(prev>=distinct3&&prev<=cube || cls>=distinct3&&cls<=cube)){
                assert(!(oq&&oq==q));
                ++joins[{f-1,prev,cls,int(a%4),int((u-2)%4),int(u%4),oq,q}];
            }
            prev=cls;oq=q;
        }
    }
    assert(carrier_count>0);std::cout<<"META "<<carrier_count<<" "<<prime_bank_max<<"\n";
    for(auto &tab:{&counts,&joins})for(auto &[k,n]:*tab){
        std::cout<<(tab==&counts?"C":"J");for(int i:k)std::cout<<" "<<i;std::cout<<" "<<n<<"\n";
    }
    for(auto [k,v]:examples){std::cout<<"X "<<k;for(U i:v)std::cout<<" "<<i;std::cout<<"\n";}
}
