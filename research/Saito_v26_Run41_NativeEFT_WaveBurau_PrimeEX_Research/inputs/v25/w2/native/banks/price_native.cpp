// Scale-2^43 independent receiver. A signed polynomial coefficient may use either moment endpoint.
#include <cstdint>
#include <cassert>
using i128=__int128_t;
using i64=int64_t;
constexpr int q=43;
i64 rnd(i128 n,bool up){constexpr i64 unit=i64(1)<<q; i128 low=n/unit; i128 rem=n%unit; if(up && rem>0)low++; if(!up && rem<0)low--;assert(low<=INT64_MAX && low>=INT64_MIN);return i64(low);}
extern "C" void reprice(int bins,int cols,const i64* moments,const i64* coefficients,i64* out){
 i128 lo=0,hi=0;
 for(int i=0;i<bins;i++){
  for(int k=0;k<cols;k++){
   auto m=moments+2*(i*cols+k);auto c=coefficients+2*(i*cols+k);
   lo+=rnd(i128(c[0])*m[c[0]<0],false);
   hi+=rnd(i128(c[1])*m[c[1]>=0],true);
  }
 }
 assert(lo>=INT64_MIN && hi<=INT64_MAX);
 out[0]=lo;out[1]=hi;
}
