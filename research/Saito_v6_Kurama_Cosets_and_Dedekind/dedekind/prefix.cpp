/* Exact harmonic prime prefixes at a supplied finite set of physical cuts. */
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U=std::uint64_t;
using Wide=unsigned __int128;
struct Sum {U count=0; Wide ticks=0;};
std::string digits(Wide n) {
 std::string w;
 do {w.push_back('0'+n%10); n/=10;} while(n);
 std::reverse(w.begin(),w.end()); return w;
}
int main() {
 U d,y,n; if(!(std::cin>>d>>y>>n))return 1;
 if(!d||!n||d>=10000)return 1;
 std::vector<int> sig(d),gate(d);
 for(U k=0;k<d;k++)std::cin>>sig[k]>>gate[k];
 std::vector<U> cuts(n);for(auto& x:cuts)std::cin>>x;
 U hi=cuts.back(),root=0;while((root+1)*(root+1)<=hi)++root;
 if(hi>3000000000ULL||cuts.front()!=y)return 1;
 assert(root*root<=hi && (root+1)*(root+1)>hi);
 if (hi>3000000000ULL || hi > (~Wide(0))/(Wide(1000000000000000000ULL)*1000000000)) return 4;
 std::vector<unsigned char> base(root+1,1);
 assert(root<=base.size()-1);
 std::vector<U> primes;
 for(U p=2;p<=root;p++)if(base[p]) {
   primes.push_back(p);
   for(U j=p*p;j<=root;j+=p)base[j]=0;
 }
 Wide scale=1;for(int i=0;i<27;i++)scale*=10;
 Sum acc[4];U which=0;
 auto write=[&]{std::cout<<cuts[which];for(auto a:acc)std::cout<<" "<<a.count<<" "<<digits(a.ticks);std::cout<<"\n";++which;};
 write();
 for(U l=y+1;l<=hi;) {
   U r=std::min(hi,l+(1<<19)-1);std::vector<unsigned char> ok(r-l+1,1);
   for(U p:primes) {
     if(p*p>r)break;
     U st=std::max(p*p,((l+p-1)/p)*p);
     for(U j=st;j<=r;j+=p)ok[j-l]=0;
   }
   for(U j=l;j<=r;j++){
     if(ok[j-l]) {
       U res=j%d;auto s=sig[res];if(!s)return 2;
       auto i=s==1?2:0;
       auto h=scale/j;acc[i].count++;acc[i].ticks+=h;
       if(gate[res]){acc[i+1].count++;acc[i+1].ticks+=h;}
     }
     if(which<cuts.size()&&cuts[which]==j)write();
   }
   l=r+1;
 }
 return which==n?0:3;
}
