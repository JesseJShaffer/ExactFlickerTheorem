#include <gmp.h>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <vector>
using I=int64_t;using U=uint32_t;using B=uint8_t;using Big=__int128_t;
// Base 2^24 digit multiplication. The coefficient bound is checked on both binary operands.
extern "C" I product(const B* lower,I nl,const B* upper,I nu,I offset,I count,U* result){
    I l=0,u=0;for(I i=0;i<nl;++i)l+=lower[i];for(I i=0;i<nu;++i)u+=upper[i];
    if(std::min(l,u)>=(1<<24))return 1;
    std::vector<B>a(3*nl),b(3*nu);
    for(I i=0;i<nl;++i)a[3*i]=lower[i];
    for(I i=0;i<nu;++i)b[3*i]=upper[i];
    mpz_t A,Bb,C;mpz_inits(A,Bb,C,nullptr);
    mpz_import(A,nl,-1,3,-1,0,a.data());mpz_import(Bb,nu,-1,3,-1,0,b.data());
    a.clear();a.shrink_to_fit();b.clear();b.shrink_to_fit();
    mpz_mul(C,A,Bb);mpz_clears(A,Bb,nullptr);
    std::vector<B> c(3*(nl+nu+1));size_t sz=0;mpz_export(c.data(),&sz,-1,3,-1,0,C);mpz_clear(C);
    for(I j=0;j<count;++j){I k=(offset+j)*3;result[j]=c[k]+(U(c[k+1])<<8)+(U(c[k+2])<<16);}
    return 0;
}
// Direct denominator and loss profiles on the frozen physical upper bank. Columns n_p,h_p.
// The compact rough bank is ordered by b, so one reverse pass accounts for all square onsets.
extern "C" void profile(I E,const B* pa,I first,I lowerlast,const U* b,const U* owner,I nr,
                         const U* ps,I np,I* out){
    I F=0,j=np-1;
    for(I i=nr;i-->0;){
        I y=b[i];while(j>=0 && I(ps[j])*ps[j]>y){out[2*j]=F;--j;}
        I a=E-y;if(a<first||a>lowerlast||!pa[(a-first)/2])continue;
        ++F;if(owner[i])++out[2*(owner[i]-1)+1];
    }
    while(j>=0){out[2*j]=F;--j;}
}
// For each target, return rigorous outward fixed-point safety comparison terms.
extern "C" void sweep(const I* E,I nt,const B* pa,I first,I last,const U* b,const U* owner,I nr,
                      const U* ps,I np,const U* rem,I upperfirst,I upperlast,I z,I* result){
    const I S=I(1)<<42;
    #pragma omp parallel for num_threads(5) schedule(dynamic,16)
    for(I t=0;t<nt;++t){
        std::vector<I> h(2*np);
        I e=E[t];profile(e,pa,first,last,b,owner,nr,ps,np,h.data());
        I F=h[0]; // caller supplies F independently (p_min^2 <= first b on production clips).
        I res=0;I loB=0,hiB=0,loV=0,hiV=0;
        for(I j=0;j<np;++j){
            I p=ps[j],n=h[2*j],hit=h[2*j+1],opp=e-p;
            if(p>=first&&p<=last&&opp>=upperfirst&&opp<=upperlast&&opp>=p*p){
                U r=rem[(opp-upperfirst)/2];if(!r||r>z)--n;
            }
            if(e%p==0){res+=hit;continue;}if(n==0)continue;
            I den=F*(p-1);Big num=Big(S)*n;
            loB+=num/den;hiB+=(num+den-1)/den;
            I delta=std::max<I>(0,hit*(p-1)-n);Big vn=Big(S)*delta*delta,vd=Big(den)*n;
            loV+=vn/vd;hiV+=(vn+vd-1)/vd;
        }
        I* v=result+6*t;v[0]=F;v[1]=res;v[2]=loB;v[3]=hiB;v[4]=loV;v[5]=hiV;
    }
}
