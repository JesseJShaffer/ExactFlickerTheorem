// Enumerate exact midpoint residues for the consecutive arms with CRT multiplicities.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#include <algorithm>
using I=std::int64_t; using Z=__int128_t;
const int primes[]={3,5,7,11,13,17,19,23};
const int ds[]={15,21,35,105};
const std::vector<std::array<int,4>> prices={{0,0,0,0},{6,0,0,0},{0,0,0,4},{4,2,1,1},{3,2,1,1},{4,3,2,1},{2,2,2,4},{1,1,1,5},{6,3,2,2},{5,4,3,2},{2,3,2,2},{3,3,3,3}};
using Table=std::map<std::pair<I,int>,I>;using Arm=std::array<I,4>;
std::vector<Table> tabs;std::vector<Z> eta;int arms,edge;
std::string str(Z n){if(!n)return "0";std::string s;while(n){s.push_back(char('0'+n%10));n/=10;}std::reverse(s.begin(),s.end());return s;}
void emit(int k,Arm a,Arm head,I mult){
 if(k<8){
    int p=primes[k];std::map<int,int> pattern;
    for(int m=0;m<p;m++){int mask=0;for(int i=0;i<arms;i++)if((m+i)%p==0)mask|=1<<i;pattern[mask]++;}
    for(auto [mask,n]:pattern){Arm b=a,h=head;
      for(int i=0;i<arms;i++){bool hit=mask>>i&1;b[i]*=p-2+hit;if(hit&&p<=7)h[i]*=p;}
      emit(k+1,b,h,mult*n);
    }
    return;
 }
 for(size_t z=0;z<prices.size();z++){
   I s=0;int units=0;Z squares=0;
   for(int i=0;i<arms;i++){
     int u=32;for(int j=0;j<4;j++)if(head[i]%ds[j]==0)u-=prices[z][j];
     assert(u>0);u*=(arms==4&&(i==0||i==3)?edge:4);units+=u;I b=u*a[i];s+=b;squares+=Z(b)*b;
   }
   tabs[z][{s,units}]+=mult;
   eta[z]+=Z(mult)*((squares*100000000+s-1)/s);
 }
}
int main(){
 // Each weight is at most 128 times the largest possible local-factor product.
 Z head_bound=1,period=1;
 for(int p:primes){head_bound*=p-1;period*=p;}
 Z component=128*head_bound;
 assert(4*component<(Z(1)<<62) && period<(Z(1)<<62));
 assert(4*component*component*100000000<(Z(1)<<125));
 // sum_i b_i^2 / sum_i b_i <= largest component in each residue atom.
 assert(period*(component*100000000+1)<(Z(1)<<125));
 for(arms=2;arms<=4;arms++)for(edge=(arms==4?1:4);edge<=4;edge++){
   tabs.assign(prices.size(),{});eta.assign(prices.size(),0);emit(0,{1,1,1,1},{1,1,1,1},1);
   for(size_t i=0;i<prices.size();i++){
    std::cout<<"P "<<arms<<" "<<edge;for(auto x:prices[i])std::cout<<" "<<x;std::cout<<" "<<str(eta[i])<<"\n";
    for(auto [k,h]:tabs[i])std::cout<<k.first<<" "<<k.second<<" "<<h<<"\n";
   }
 }
}
