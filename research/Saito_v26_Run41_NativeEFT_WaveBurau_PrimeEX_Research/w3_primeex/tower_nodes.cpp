// Directed 160-bit MPFR samples of the complete erfc debit. The ABI declarations
// expose only public MPFR functions on Debian's LP64 GMP platform.
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
extern "C" {
struct M {long prec;int sign;long exp;mp_limb_t *limbs;};
void mpfr_init2(M*,long); void mpfr_clear(M*);
int mpfr_set_ui(M*,unsigned long,int); int mpfr_const_pi(M*,int);
int mpfr_sqrt(M*,const M*,int);int mpfr_exp(M*,const M*,int);
int mpfr_erfc(M*,const M*,int);int mpfr_div(M*,const M*,const M*,int);
int mpfr_add(M*,const M*,const M*,int);int mpfr_mul(M*,const M*,const M*,int);
int mpfr_mul_ui(M*,const M*,unsigned long,int);int mpfr_ui_div(M*,unsigned long,const M*,int);
int mpfr_div_ui(M*,const M*,unsigned long,int);int mpfr_sub(M*,const M*,const M*,int);
int mpfr_neg(M*,const M*,int);int mpfr_cmp_ui(const M*,unsigned long);
int mpfr_mul_2ui(M*,const M*,unsigned long,int);int mpfr_get_z(mpz_ptr,const M*,int);
int mpfr_log(M*,const M*,int);
}
constexpr int DN=3,UP=2;
struct R:M {R(){mpfr_init2(this,160);}~R(){mpfr_clear(this);} R(const R&)=delete;};
mpz_class tick(R& r,int round) {R t;mpfr_mul_2ui(&t,&r,112,round);mpz_class o;mpfr_get_z(o.get_mpz_t(),&t,round);return o;}
int main(int argc,char**argv) {
 assert(argc==4);unsigned D=std::strtoul(argv[1],nullptr,10),m=std::strtoul(argv[2],nullptr,10),vden=std::strtoul(argv[3],nullptr,10);
 const int nmax=20000; std::vector<int> px(nmax+1),ord(nmax+1);
 for(int n=1;n<=nmax;++n){std::cin>>px[n]>>ord[n]; assert(0<=px[n]&&px[n]<=ord[n]);}
 std::vector<R> il(nmax+1),iu(nmax+1);
 for(int n=1;n<=nmax;++n)if(ord[n]) {R nl,nu;
  mpfr_set_ui(&nl,n,DN);mpfr_sqrt(&nu,&nl,UP);mpfr_sqrt(&nl,&nl,DN);
  mpfr_ui_div(&il[n],1,&nu,DN);mpfr_ui_div(&iu[n],1,&nl,UP);}
 R dl,du,pil,piu,xl,xu;
 mpfr_set_ui(&dl,D,DN);mpfr_sqrt(&du,&dl,UP);mpfr_sqrt(&dl,&dl,DN);
 mpfr_const_pi(&pil,DN);mpfr_const_pi(&piu,UP);
 mpfr_div(&xl,&pil,&du,DN);mpfr_mul_ui(&xl,&xl,2*vden,DN);
 mpfr_div(&xu,&piu,&dl,UP);mpfr_mul_ui(&xu,&xu,2*vden,UP);
 for(unsigned j=0;j<=12*m;++j) {
  R tl,tu,al,au,plo,phi,olo,ohi,t,s,vl,vu,neg,ent,one;
  mpfr_set_ui(&tl,j,DN);mpfr_div_ui(&tl,&tl,m,DN);mpfr_div_ui(&tu,&tl,1,UP);
  assert((m&(m-1))==0); // j/m exact
  mpfr_exp(&tl,&tl,DN);mpfr_exp(&tu,&tu,UP);mpfr_mul(&al,&tl,&xl,DN);mpfr_mul(&au,&tu,&xu,UP);
  for(R* v:{&plo,&phi,&olo,&ohi})mpfr_set_ui(v,0,DN);
  int cut=0;
  for(int n=1;n<=nmax;++n){
   mpfr_mul_ui(&t,&al,n,DN);if(mpfr_cmp_ui(&t,104)>0)break;
   cut=n;if(!ord[n])continue;
   mpfr_sqrt(&t,&t,DN);mpfr_erfc(&vu,&t,UP);mpfr_mul(&vu,&vu,&iu[n],UP);
   mpfr_mul_ui(&s,&au,n,UP);mpfr_sqrt(&s,&s,UP);mpfr_erfc(&vl,&s,DN);mpfr_mul(&vl,&vl,&il[n],DN);
   if(px[n]){mpfr_mul_ui(&t,&vl,px[n],DN);mpfr_add(&plo,&plo,&t,DN);
             mpfr_mul_ui(&t,&vu,px[n],UP);mpfr_add(&phi,&phi,&t,UP);}
   mpfr_mul_ui(&t,&vl,ord[n],DN);mpfr_add(&olo,&olo,&t,DN);
   mpfr_mul_ui(&t,&vu,ord[n],UP);mpfr_add(&ohi,&ohi,&t,UP);
  }
  // 2 exp(-(cut+1)*alpha)/(1-exp(-alpha)) covers the remaining infinite sums.
  mpfr_neg(&neg,&al,UP);mpfr_mul_ui(&t,&neg,cut+1,UP);mpfr_exp(&ent,&t,UP);
  mpfr_mul_ui(&ent,&ent,2,UP);mpfr_exp(&t,&neg,UP);mpfr_set_ui(&one,1,DN);
  mpfr_sub(&t,&one,&t,DN);mpfr_div(&ent,&ent,&t,UP);
  mpfr_add(&phi,&phi,&ent,UP);mpfr_add(&ohi,&ohi,&ent,UP);
  if(j==12*m)assert(mpfr_cmp_ui(&al,512)>0);
  std::cout<<tick(plo,DN)<<" "<<tick(phi,UP)<<" "<<tick(olo,DN)<<" "<<tick(ohi,UP)<<"\n";
 }
}
