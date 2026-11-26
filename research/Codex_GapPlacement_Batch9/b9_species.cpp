#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <vector>
using I=int64_t; using U=uint32_t; using B=uint8_t; using Wide=__int128_t;
constexpr I SCALE=I(1)<<44;

// Per segment, retain the residual and prime powers. Reverse order in the audit
// verifies order-independent LPF, GPF, square kernel, ranks and raw multiplicity.
extern "C" I classify(I lo,I hi,const U* primes,I np,I audit,const B* truth,
                      U* low,B* classes,B* raw,I* greatest,I* ranks){
  const I n=(hi-lo)/2+1,block=200000;
  I bad=0;
  #pragma omp parallel for num_threads(6) schedule(dynamic) reduction(+:bad)
  for(I off=0;off<n;off+=block){
    I size=std::min(block,n-off),left=lo+2*off,right=left+2*(size-1);
    std::vector<I> rem(size),T(size,1);
    std::vector<B> odd(size),half(size),omega(size);
    for(I j=0;j<size;++j)rem[j]=left+2*j;
    I stop=1;
    while(stop<np && I(primes[stop])*primes[stop]<=right)++stop;
    for(I t=1;t<stop;++t){
      I p=primes[audit?stop-t:t];
      I mult=std::max(p,(left+p-1)/p);
      for(I j=(p*(mult+(mult%2==0))-left)/2;j<size;j+=p){
        I h=off+j;
        low[h]=low[h]?std::min<I>(low[h],p):p;
        greatest[h]=std::max(greatest[h],p);++raw[h];
        I e=0;do {rem[j]/=p;++e;}while(rem[j]%p==0);
        for(I d=0;d<e/2;++d)T[j]*=p;
        odd[j]+=e%2;half[j]+=e/2;omega[j]+=e;
      }
    }
    std::array<I,4*20*20> local{};
    for(I j=0;j<size;++j){
      I h=off+j,x=left+2*j;
      if(rem[j]>1){++odd[j];++omega[j];if(low[h])greatest[h]=std::max(greatest[h],rem[j]);}
      I d=x/(T[j]*T[j]),c=std::gcd(d,T[j]),s=T[j]/c,r=d/c;
      I cls=low[h]?(T[j]>1?2:(omega[j]==2?1:3)):0;
      bad+=(r*s*s*c*c*c!=x || d*T[j]*T[j]!=x || (x>1 && ((omega[j]==1)+(T[j]==1&&odd[j]>=2)+(T[j]>1)!=1)));
      if(audit && x>1)bad+=(bool(truth[h])!=(cls==0));
      classes[h]=cls;
      if(x>1){I a=odd[j]+half[j],b=odd[j]+(T[j]>1);assert(a<20&&b<20);++local[(cls*20+a)*20+b];}
    }
    #pragma omp critical
    for(size_t j=0;j<local.size();++j)ranks[j]+=local[j];
  }
  return bad;
}

// Per target and cutoff, one column per LPF. Each window rebuilds its own F.
// prof=[eligible-F, squarefree semiprime, all powered, squarefree composite cofactor].
extern "C" I profile(I E,I lo,const U* low,const B* cls,const B* raw,const I* donors,I nd,
                     const U* ps,I np,I z,int32_t* prof,I* s,I* moments){
  std::vector<U> f;f.reserve(nd);
  std::vector<int> idx(ps[np-1]+1,-1);
  for(int j=0;j<np;++j)idx[ps[j]]=j;
  for(I j=0;j<nd;++j){
    I a=donors[j],b=E-a,h=(b-lo)/2;U p=low[h];B c=cls[h];
    ++s[c];if(!p){s[4]+=a%4==1?1:-1;}
    if(p && p<=z)continue;
    f.push_back(a);
    if(!p)continue;
    I m=raw[h];s[5]+=m;s[6]+=m*(m-1)/2;s[7]+=m*(m-1)*(m-2)/6;
    if(p>ps[np-1]||idx[p]<0||c<1||c>3)return 1;
    ++prof[4*idx[p]+c];
    if(E%p==0)++s[8];
  }
  const I F=f.size();s[9]=F;
  for(I j=0;j<np;++j){
    I p=ps[j];auto row=prof+4*j;
    I limit=E-p*p;
    I n=std::upper_bound(f.begin(),f.end(),limit)-f.begin();
    if(p<=limit && std::binary_search(f.begin(),f.end(),p))--n;
    row[0]=n-F;
    if(E%p==0 || !n)continue;
    auto record=[&](I col,Wide num,Wide den){
      Wide t=num*SCALE;
      moments[col*2]+=I(t/den);
      moments[col*2+1]+=I(t/den)+(t%den!=0);
    };
    record(0,n,Wide(F)*(p-1));
    I h=0;
    for(int t=1;t<=3;++t){
      h+=row[t];
      I diff=std::max<I>(0,h*(p-1)-n);
      record(t,Wide(diff)*diff,Wide(F)*n*(p-1));
    }
  }
  return 0;
}
