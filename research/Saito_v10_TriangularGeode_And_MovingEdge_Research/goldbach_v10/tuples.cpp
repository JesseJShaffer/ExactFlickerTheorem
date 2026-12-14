// Compressed exact CRT state multiplicities on the consecutive midpoint head.
#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using I=std::int64_t;using Z=__int128_t;using Arm=std::array<I,12>;
const int primes[]={3,5,7,11,13,17,19,23};
const int ds[]={15,21,35,105};
using Four=std::array<int,4>;
const Four prices[]={{0,0,0,0},{4,3,2,1},{3,2,1,1},{1,1,1,5},{0,0,0,4}};
const int tq[]={0,700,1225,980}; // floor(1000*t*(1+h)/d) at widest pins
struct Profile{
 int r,edge;Four price; Z eta=0; I total=0;
 std::array<std::vector<I>,4> hist;
 Profile(int a,int b,Four c):r(a),edge(b),price(c){for(auto& h:hist)h.resize(500000);}
 void record(Arm a,Arm head,I mult){
    I sum=0,units=0;Z sq=0;
    for(int i=0;i<r;i++){
       int u=32;for(int j=0;j<4;j++)if(head[i]%ds[j]==0)u-=price[j];
       u*=i==0||i==r-1?edge:4;units+=u;I v=a[i]*u;sum+=v;sq+=Z(v)*v;
    }
    eta+=Z(mult)*((sq*1000000+sum-1)/sum);total+=mult;
    // 1000*16*C_23/(128*prod(p-2)) in lowest terms.
    constexpr I num=16900975LL,den=1614437941248LL;
    I milli=(Z(sum)*num+den-1)/den;
    for(int k=0;k<4;k++){
      // upper milli-capacity, alpha=1/100 for representation and 2/100 for rich
      I score=(milli*((k==0||r>=5)?101:102)*128-tq[k]*units*100+12799)/(12800);
      assert(score>0&&size_t(score)<hist[k].size());hist[k][score]+=mult;
    }
 }
};
std::array<std::vector<std::pair<int,int>>,8> pattern;
std::vector<Profile> profiles;int arms;
std::string str(Z n){if(!n)return "0";std::string s;while(n){s.push_back(char('0'+n%10));n/=10;}std::reverse(s.begin(),s.end());return s;}
void emit(int k,Arm a,Arm head,I m){
 if(k==8){for(auto& p:profiles)p.record(a,head,m);return;}
 int p=primes[k];for(auto [mask,num]:pattern[k]){Arm b=a,h=head;
   for(int i=0;i<arms;i++){int bit=mask>>i&1;b[i]*=p-2+bit;if(bit&&p<=7)h[i]*=p;}
   emit(k+1,b,h,m*num);
 }
}
int main(){
 Z component=128,per=1;
 for(int p:primes){component*=p-1;per*=p;}
 assert(12*component<(Z(1)<<62) && 12*component*component*1000000<(Z(1)<<120));
 assert(per*(component*1000000+1)<(Z(1)<<124));
 for(int length: {6,8,10,12}){
    arms=length;profiles.clear();
    for(int edge: {1,2,3,4})for(Four ps: {Four{0,0,0,4},Four{1,1,1,5}})profiles.emplace_back(arms,edge,ps);
    for(int k=0;k<8;k++){int p=primes[k];std::map<int,int> masks;for(int x=0;x<p;x++){
        int v=0;for(int i=0;i<arms;i++)if(locate(x+i,p,6,p).rem==0)v|=(1<<i);masks[v]++;}
        pattern[k].assign(masks.begin(),masks.end());
    }
    Arm a,h;a.fill(1);h.fill(1);emit(0,a,h,1);
    for(auto& pr:profiles){std::cout<<"P "<<arms<<" "<<pr.edge;for(int v:pr.price)std::cout<<" "<<v;
      std::cout<<" "<<str(pr.eta)<<" "<<pr.total<<"\n";
      for(int k=0;k<4;k++){std::cout<<"H "<<k;
        for(size_t j=1;j<pr.hist[k].size();j++)if(pr.hist[k][j])std::cout<<" "<<j<<" "<<pr.hist[k][j];
        std::cout<<"\n";}
    }
 }
}
