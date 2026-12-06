// Exact Jordan-weighted variance of the squarefree factorial bank head.
#include "../common/coordinates.hpp"
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;using I=std::int64_t;using Z=__uint128_t;
int main(){
 const int q=1000003;
 const U S=U(1)<<26;
 const U max_target=q-1,prime_bank_max=q-1;assert(iroot(max_target)<=prime_bank_max);
 std::vector<int> mu(q,1);std::vector<U> jordan(q);
 std::vector<char> hit(q);
 for(int i=1;i<q;i++)jordan[i]=U(i)*i;
 for(int p=2;p<q;p++)if(!hit[p]){
   U pp=U(p)*p;
   for(int j=p;j<q;j+=p){hit[j]=1;mu[j]=-mu[j];jordan[j]-=jordan[j]/pp;}
   for(U j=pp;j<q;j+=pp)mu[j]=0;
 }
 I sum=0,raw=0;Z hi=0;
 for(int d=1;d<q;d++)if(mu[d]){sum+=mu[d]*(I(1)<<44)/d;raw+=mu[d];}
 for(int f=2;f<q;f++){
   I a=0;int cnt=0;
   for(int k=1;k<=(q-1)/f;k++)if(mu[k*f]){auto addr=locate(k*f,f,6,f);assert(addr.cof==U(k) && addr.rem==0);a+=mu[k*f]*I(S/k);cnt++;}
   U b=U(a<0?-a:a)+cnt;Z top=Z(b)*b*jordan[f],bot=U(f)*f;
   hi+=(top+bot-1)/bot;
 }
 auto print=[](Z n){char s[42];int i=0;do{s[i++]=char('0'+(n%10));n/=10;}while(n);while(i)std::cout<<s[--i];};
 print(hi);std::cout<<" "<<12*S*S<<" "<<sum<<" "<<q<<" "<<raw<<"\n";
}
