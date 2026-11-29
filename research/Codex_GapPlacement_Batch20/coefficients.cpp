#include <cstdint>
#include <vector>
#include <cassert>
extern "C" void media(int N,const int8_t* ch,int32_t* raw,int32_t* px){
 std::vector<int> lpf(N+1),ps,rem(N+1);
 std::vector<uint8_t> depth(N+1);raw[1]=px[1]=1;
 for(int n=2;n<=N;n++){
   if(!lpf[n]){lpf[n]=n;ps.push_back(n);}
   int p=lpf[n],v=n/p,e=depth[n]=lpf[v]==p?depth[v]+1:1;
   int r=rem[n]=e==1?v:rem[v],c=ch[p];
   raw[n]=raw[r]*(c==1?e+1:c==0?1:int(e%2==0));
   px[n]=px[r]*(c==1?2:c==0?int(e==1):0);
   assert(px[n]<=raw[n]);
   for(auto q:ps){if(q>p || q>N/n)break;lpf[q*n]=q;}
 }
}
