#include <gmp.h>
#include <algorithm>
#include <cstdint>
#include <vector>
using I=int64_t;using U=uint32_t;using W=uint64_t;using Big=__uint128_t;

// Unweighted autocorrelation with carry-free base 2^32. A coefficient
// counts ordered pairs at one positive separation and is at most bank size.
extern "C" I moments(const I* a,I n,I stride,const U* divisions,const U* den,const U* group,I nd,
                      I ng,I precise,U* hits,W* out){
  if(n<=1 || n>=I(1)<<32)return 1;
  I span=(a[n-1]-a[0])/stride;
  std::vector<U> f(span+1),r(span+1),corr(2*span+1);
  for(I j=0;j<n;++j){
    I h=(a[j]-a[0])/stride;
    if(a[j]-a[0]!=h*stride)return 2;
    f[h]=1;r[span-h]=1;
  }
  mpz_t F,R,C;mpz_inits(F,R,C,nullptr);
  mpz_import(F,f.size(),-1,4,0,0,f.data());mpz_import(R,r.size(),-1,4,0,0,r.data());
  mpz_mul(C,F,R);size_t count=0;mpz_export(corr.data(),&count,-1,4,0,0,C);
  mpz_clears(F,R,C,nullptr);
  if(count!=corr.size() || corr[span]!=n)return 3;
  std::vector<Big> lower(ng),upper(ng);
  for(I j=0;j<nd && divisions[j]<=span;++j){
    const I d=divisions[j];
    W m=0;
    if(d==1)m=W(n)*(n-1)/2;
    else for(I t=d;t<=span;t+=d)m+=corr[span+t];
    // d>=13 except at the diagonal-free base d=1. Split exact counts into two limbs.
    if(precise){hits[j*2]=U(m);hits[j*2+1]=U(m>>32);}
    Big v=Big(m)<<56;
    lower[group[j]]+=v/den[j];upper[group[j]]+=(v+den[j]-1)/den[j];
  }
  Big l=0,h=0;
  for(I t=0;t<ng;++t){
    l+=lower[t];h+=upper[t];
    out[4*t]=W(l);out[4*t+1]=W(l>>64);out[4*t+2]=W(h);out[4*t+3]=W(h>>64);
  }
  return 0;
}
