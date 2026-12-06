// Segmented square-cutoff residuals; certified MPFR lower ticks have a two-tick outward allowance.
#include <gmp.h>
#include <array>
#include <fstream>
#include <iostream>
#include <string>
#include <cassert>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <numeric>
#include <map>
#include <cstddef>
#include <cstring>
using u128=__uint128_t;
using i64=int64_t;
static_assert(sizeof(long)==8 && sizeof(void*)==8 && sizeof(mp_limb_t)==8 && GMP_NUMB_BITS==64);
#if __has_include(<mpfr.h>)
#include <mpfr.h>
using MpNumber=__mpfr_struct;
constexpr auto down=MPFR_RNDD;
static_assert(sizeof(MpNumber)==32);
#else
// MPFR 4.x public __mpfr_struct ABI on LP64. Prefer the installed header when available.
struct MpNumber {long prec;int sign;long exp;mp_limb_t* limbs;};
static_assert(sizeof(MpNumber)==32 && offsetof(MpNumber,prec)==0 && offsetof(MpNumber,sign)==8 && offsetof(MpNumber,exp)==16 && offsetof(MpNumber,limbs)==24);
constexpr int down=3;
extern "C" {
void mpfr_init2(MpNumber*,long);void mpfr_clear(MpNumber*);
int mpfr_set_ui(MpNumber*,unsigned long,int);int mpfr_log(MpNumber*,const MpNumber*,int);
const char* mpfr_get_version();int mpfr_sqrt_ui(MpNumber*,unsigned long,int);
int mpfr_mul_2ui(MpNumber*,const MpNumber*,unsigned long,int);int mpfr_get_z(mpz_ptr,const MpNumber*,int);
}
#endif
std::string dec(u128 a){if(!a)return "0";std::string s;while(a){s.push_back('0'+a%10);a/=10;}std::reverse(s.begin(),s.end());return s;}
struct LogCache{
    MpNumber a;mpz_t out;std::vector<uint32_t> id;std::vector<u128> val{0};
    explicit LogCache(int max):id((max+2)/2){mpfr_init2(&a,160);mpz_init(out);}
    ~LogCache(){mpfr_clear(&a);mpz_clear(out);}
    u128 operator()(unsigned n){
        if(n==1)return 0;
        assert(n%2);auto&i=id[n/2];if(i)return val[i];
        mpfr_set_ui(&a,n,down);mpfr_log(&a,&a,down);mpfr_mul_2ui(&a,&a,96,down);mpfr_get_z(out,&a,down);
        assert(mpz_size(out)<=2);u128 t=(u128(mpz_getlimbn(out,1))<<64)+mpz_getlimbn(out,0);i=val.size();val.push_back(t);return t;
    }
};
struct Cell{long long count=0,terms=0;u128 lower=0;};
struct Matrix{
    int n;std::vector<Cell> t;
    explicit Matrix(int n):n(n),t(n*n){}
    void add(const std::vector<int>&hits,u128 sum,int nt,int m){
        if(!m)return;
        for(int a:hits)for(int b:hits){auto&c=t[a*n+b];c.lower+=m*sum;c.terms+=m*nt;c.count+=m;}
    }
};
int main(int argc,char**argv){
    assert(argc==2 && std::strncmp(mpfr_get_version(),"4.",2)==0);
    if(std::string(argv[1])=="--arithmetic-check"){
        LogCache check(1000209);for(unsigned x:{1,3,7,17,97,99991,999983,1000209}) std::cout<<x<<" "<<dec(check(x))<<"\n";
        MpNumber r;mpfr_init2(&r,256);mpz_t t;mpz_init(t);
        mpfr_sqrt_ui(&r,2,down);mpfr_mul_2ui(&r,&r,180,down);mpfr_get_z(t,&r,down);gmp_printf("2 %Zd\n",t);
        mpz_clear(t);mpfr_clear(&r);return 0;
    }
    std::ofstream o(argv[1]);int shifts[]={2,4,6,12,30,210};
    std::vector<int> all;for(int p=2;p<=10002;p++){bool prime=true;for(int q:all){if(q*q>p)break;if(!(p%q)){prime=false;break;}}if(prime)all.push_back(p);}
    std::vector<int>E;for(int e=1;e<=256;e++){if(std::gcd(e,30)!=1)continue;bool sq=false;for(int p:all){if(p*p>e)break;if(e%(p*p)==0)sq=true;}if(!sq)E.push_back(e);}
    for(int X:{1000000,10000000,100000000}){
        const int L=X/2;
        int z=1;while((z+1)*(z+1)<=X+210)z++;
        LogCache logs(X+210);
        Cell species[2][6][2][6]={},total[2][6][2]={};
        int low[2][6][2]={},up[2][6][2]={};
        std::map<int,int> miss[2][6][2];
        std::vector<Matrix> matrices;if(X==1000000)for(int i=0;i<3*8;i++) matrices.emplace_back(E.size());
        for(int start=L+1;start<=X;start+=1<<18){
            int len=std::min(X-start+1,1<<18),n=len+210;
            std::vector<unsigned> rem(n);std::iota(rem.begin(),rem.end(),start);
            std::vector<uint8_t> omega(n);std::vector<unsigned short> first(n),last(n);
            for(auto p:all){
                if(p>z)break;
                for(int j=(p-start%p)%p;j<n;j+=p){
                    if(!first[j])first[j]=p;
                    last[j]=p;
                    do{rem[j]/=p;omega[j]++;}while(rem[j]%p==0);
                }
            }
            std::vector<u128> lp(n);for(int i=0;i<n;i++)if(std::gcd(start+i,30)==1)lp[i]=logs(rem[i]);
            for(int k=0;k<6;k++){
                int d=shifts[k],dk=(d==2?0:d==6?1:2);
                for(int j=0;j<len;j++){
                    int x=start+j,y=x+d,jy=j+d;if(std::gcd(x,30)!=1||std::gcd(y,30)!=1)continue;
                    int ca=rem[j]==unsigned(x)?0:rem[j]>1?1:2,cb=rem[jy]==unsigned(y)?0:rem[jy]>1?1:2;
                    int a=std::min(ca,cb),b=std::max(ca,cb);
                    int s=a==0?b:a==1?b+2:5;
                    u128 t=lp[j]+lp[jy];int terms=(rem[j]>1)+(rem[jy]>1),ch=x%4==3;
                    for(int w=0;w<=int(x%7&&y%7);w++){
                        low[w][k][ch]+=(ca==0);up[w][k][ch]+=(cb==0);
                        if(ca==0&&cb!=0){assert(first[jy]>2);miss[w][k][ch][first[jy]]++;}
                        for(Cell*c:{&species[w][k][ch][s],&total[w][k][ch]}){
                            c->count++;c->terms+=terms;c->lower+=t;
                        }
                    }
                    if(X==1000000 && (d==2||d==6||d==30)){
                        std::vector<int>hits;long long product=(long long)x*y;
                        for(int e=0;e<int(E.size());e++) if(product%E[e]==0)hits.push_back(e);
                        auto*m=&matrices[8*dk];m[0].add(hits,t,terms,1);
                        if(ca)continue;
                        if(cb==0){for(int i=1;i<8;i++)m[i].add(hits,t,terms,i==1?1:2);continue;}
                        if(omega[jy]+(rem[jy]>1)!=2)continue;
                        m[2].add(hits,t,terms,2);
                        if(cb==1)m[3].add(hits,t,terms,2);
                        for(int i=0,R=64;i<3;i++,R*=2){
                            int div=(first[jy]>R)+(last[jy]>R&&last[jy]!=first[jy]);
                            m[i+4].add(hits,t,terms,2-div);
                        }
                        if(cb==1)m[7].add(hits,t,terms,1+(first[jy]<=256));
                    }
                }
            }
        }
        for(int w=0;w<2;w++)for(int k=0;k<6;k++)for(int ch=0;ch<2;ch++){
            o<<"O "<<X<<" "<<(w?210:30)<<" "<<shifts[k]<<" "<<(ch?3:1)<<" "<<low[w][k][ch]<<" "<<up[w][k][ch];
            for(auto [p,count]:miss[w][k][ch])o<<" "<<p<<" "<<count;
            o<<"\n";
            o<<"S "<<X<<" "<<(w?210:30)<<" "<<shifts[k]<<" "<<(ch?3:1);
            for(int s=0;s<=6;s++){auto c=s==6?total[w][k][ch]:species[w][k][ch][s];o<<" "<<c.count<<" "<<dec(c.lower)<<" "<<c.terms;}o<<"\n";
        }
        if(X==1000000)for(int dk=0;dk<3;dk++)for(int k=0;k<8;k++){
            auto&m=matrices[8*dk+k];o<<"M "<<(dk==0?2:dk==1?6:30)<<" "<<k;
            for(int i=0;i<m.n;i++)for(int j=0;j<=i;j++){auto&c=m.t[i*m.n+j];o<<" "<<dec(c.lower)<<" "<<c.terms<<" "<<c.count;}
            o<<"\n";
        }
    }
}
