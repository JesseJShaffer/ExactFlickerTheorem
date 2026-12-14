#pragma once
#include <gmpxx.h>
#include <vector>
#include <array>
#include <string>
#include <iostream>
#include <stdexcept>
extern "C" {
struct LimbFloat{long prec;int sign;long exponent;mp_limb_t* limbs;};
using M=LimbFloat*;using C=const LimbFloat*;
void mpfr_init2(M,long);void mpfr_clear(M);
int mpfr_set(M,C,int);int mpfr_set_si(M,long,int);int mpfr_neg(M,C,int);
int mpfr_add(M,C,C,int);int mpfr_sub(M,C,C,int);int mpfr_mul(M,C,C,int);int mpfr_div(M,C,C,int);
int mpfr_log(M,C,int);int mpfr_exp(M,C,int);int mpfr_sqrt(M,C,int);int mpfr_cmp(C,C);
int mpfr_set_q(M,mpq_srcptr,int);int mpfr_sin(M,C,int);int mpfr_cos(M,C,int);
int mpfr_const_pi(M,int);int mpfr_const_euler(M,int);int mpfr_const_catalan(M,int);int mpfr_get_z(mpz_ptr,C,int);
}
constexpr int dn=3,up=2;
struct A{LimbFloat l,h;
 A(long n=0){mpfr_init2(&l,128);mpfr_init2(&h,128);mpfr_set_si(&l,n,dn);mpfr_set_si(&h,n,up);}
 A(const A& z):A(){*this=z;}
 A& operator=(const A& z){mpfr_set(&l,&z.l,dn);mpfr_set(&h,&z.h,up);return *this;}
 ~A(){mpfr_clear(&l);mpfr_clear(&h);}
};
A operator+(const A&a,const A&b){A z;mpfr_add(&z.l,&a.l,&b.l,dn);mpfr_add(&z.h,&a.h,&b.h,up);return z;}
A operator-(const A&a){A z;mpfr_neg(&z.l,&a.h,dn);mpfr_neg(&z.h,&a.l,up);return z;}
A operator-(const A&a,const A&b){return a+(-b);}
A operator*(const A&a,const A&b){A z,tmp;bool first=true;
 for(C x:{&a.l,&a.h})for(C y:{&b.l,&b.h}){
 mpfr_mul(&tmp.l,x,y,dn);mpfr_mul(&tmp.h,x,y,up);
 if(first||mpfr_cmp(&tmp.l,&z.l)<0)mpfr_set(&z.l,&tmp.l,dn);
 if(first||mpfr_cmp(&tmp.h,&z.h)>0)mpfr_set(&z.h,&tmp.h,up);first=false;}return z;}
A operator/(const A&a,const A&b){A z,one=1,zero;
 if(mpfr_cmp(&b.l,&zero.l)<=0&&mpfr_cmp(&b.h,&zero.h)>=0)throw std::domain_error("division by zero");
 mpfr_div(&z.l,&one.l,&b.h,dn);mpfr_div(&z.h,&one.h,&b.l,up);return a*z;}
A pwr(A a,int n){A b=1;while(n){if(n&1)b=b*a;n/=2;if(n)a=a*a;}return b;}
A f(const A&a,int(*op)(M,C,int)){A z;op(&z.l,&a.l,dn);op(&z.h,&a.h,up);return z;}
A cn(int(*op)(M,int)){A z;op(&z.l,dn);op(&z.h,up);return z;}
A sym(const A&a){A z;mpfr_neg(&z.l,&a.h,dn);mpfr_set(&z.h,&a.h,up);return z;}
long fact(int n){long r=1;for(int i=1;i<=n;i++)r*=i;return r;}
using V=std::vector<A>;
const A half=A(1)/2,pi=cn(mpfr_const_pi),eu=cn(mpfr_const_euler),lg2=f(2,mpfr_log);
