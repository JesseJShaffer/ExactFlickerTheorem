#include <gmp.h>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <algorithm>
using I=int64_t;using U=uint32_t;
struct Rational{
  mpq_t v;
  Rational(){mpq_init(v);}
  ~Rational(){mpq_clear(v);}
};
struct Four{Rational r[4];};
static void reduce(I a,I b,I E,I F,const U* ps,const int32_t* h,Four& out){
  if(b-a>1){
    I mid=(a+b)/2;
    Four right;
    reduce(a,mid,E,F,ps,h,out);reduce(mid,b,E,F,ps,h,right);
    for(int i=0;i<4;++i)mpq_add(out.r[i].v,out.r[i].v,right.r[i].v);
    return;
  }
  I p=ps[a],n=F+h[4*a];
  if(!n||E%p==0)return;
  mpq_set_si(out.r[0].v,n,F*(p-1));mpq_canonicalize(out.r[0].v);
  I tot=0;
  for(int t=1;t<4;++t){
    tot+=h[4*a+t];
    I d=std::max<I>(0,tot*(p-1)-n);
    if(!d)continue;
    auto& x=out.r[t].v;
    mpz_set_si(mpq_numref(x),d);mpz_mul_ui(mpq_numref(x),mpq_numref(x),d);
    mpz_set_ui(mpq_denref(x),F);mpz_mul_ui(mpq_denref(x),mpq_denref(x),n);
    mpz_mul_ui(mpq_denref(x),mpq_denref(x),p-1);mpq_canonicalize(x);
  }
}
extern "C" char* rational(I E,I F,I res,const U* ps,I np,const int32_t* h){
  Four v;reduce(0,np,E,F,ps,h,v);
  Rational g,safe,share,tmp;
  mpq_set_si(g.v,F-res,F);mpq_canonicalize(g.v);
  mpq_sub(g.v,g.v,v.r[0].v);
  if(mpq_sgn(g.v)<=0||mpq_sgn(v.r[0].v)<=0||mpq_sgn(v.r[3].v)<=0)return nullptr;
  mpq_mul(tmp.v,v.r[0].v,v.r[3].v);mpq_mul(safe.v,g.v,g.v);mpq_div(safe.v,safe.v,tmp.v);
  mpq_sub(share.v,v.r[2].v,v.r[1].v);mpq_div(share.v,share.v,v.r[3].v);
  char *a=mpq_get_str(nullptr,16,safe.v),*b=mpq_get_str(nullptr,16,share.v);
  char *result=(char*)malloc(strlen(a)+strlen(b)+2);
  strcpy(result,a);strcat(result," ");strcat(result,b);free(a);free(b);return result;
}
extern "C" void release(char* p){free(p);}
