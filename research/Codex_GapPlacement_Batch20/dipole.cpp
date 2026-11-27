#include <cmath>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <cassert>
using I=int64_t;
extern "C" void dipole(I D, I* delta,I* totals){
 int limit=std::sqrt(double(D-1));
 std::vector<int> factors,src;I rem=D;
 for(I p=3;p*p<=rem;p+=2)if(rem%p==0){factors.push_back(p);rem/=p;}
 if(rem>1)factors.push_back(rem);
 std::vector<std::vector<int8_t>> chi;
 for(I p:factors){
  std::vector<int8_t> a(p,-1);a[0]=0;I r=1;
  for(I k=1;k<=(p-1)/2;k++){a[r]=1;r=(r+2*k+1)%p;}
  chi.push_back(std::move(a));
 }
 auto ch=[&](I n){int s=1;for(size_t i=0;i<factors.size();i++)s*=chi[i][n%factors[i]];return s;};
 std::vector<bool> mark(limit+1);
 for(int i=2;i<=limit;i++)if(!mark[i]){
   src.push_back(i);for(I k=I(i)*i;k<=limit;k+=i)mark[k]=true;
 }
 for(I lo=2;lo<D;lo+=1<<19){
  I len=std::min<I>(1<<19,D-lo);std::vector<uint16_t> own(len);
  for(I p:src){
   if(p*p>=lo+len)break;
   for(I n=std::max(p*p,((lo+p-1)/p)*p);n<lo+len;n+=p)if(!own[n-lo])own[n-lo]=p;
  }
  for(I i=0;i<len;i++){
   I n=lo+i,p=own[i]?own[i]:n;I v=n*ch(n);
   totals[0]+=v;
   if(p<=limit)delta[p]+=(n/p)*ch(n/p);
   if(p==2)totals[1]+=v;
   else if(p<=limit)totals[2]+=v;
   else totals[3]+=v;
   if(p>2)totals[4]+=v;
   if(p>13)totals[5]+=v;
  }
 }
}
