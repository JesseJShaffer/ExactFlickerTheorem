// Certified log-cell interpolation of the physical prime atom moments at fixed w.
#include "weil_mp.cpp"
#include <gmpxx.h>
#include <fstream>
#include <numeric>
using Z=mpz_class;
using std::array;
constexpr int order=16, nodes=order+1;
using Moments=array<array<Z,nodes>,3>;
using Pulses=array<array<array<I,3>,4>,2>;
const int chars[3]={1,-4,-163};
const char* names[4]={"Fejer","Hann","B3","Sonine"};
I zi(const Z& n){I z;mpfr_set_z(z.l,n.get_mpz_t(),dn);mpfr_set_z(z.h,n.get_mpz_t(),up);return z;}
int isign(int p,int d){
    if(!d)return 1;
    if(d==1)return p==2?0:(p%4==1?1:-1);
    // -163 is a negative fundamental discriminant congruent to 1 mod 4.
    static int chi[163];
    static bool set=false;
    if(!set){for(int i=1;i<163;i++)chi[i]=-1;for(int i=1;i<163;i++)chi[i*i%163]=1;set=true;}
    return chi[p%163];
}
array<array<Z,nodes>,nodes> coefs;
void lagrange(){
    for(int j=0;j<nodes;j++){
        auto &p=coefs[j];p[0]=1;int deg=0;
        for(int k=0;k<nodes;k++)if(k!=j){
            for(int b=deg+1;b>=0;b--){p[b]*=-k;if(b)p[b]+=p[b-1];}deg++;
        }
    }
}
struct Tally{
    // Independent physical/reflected wave quotients, including prefix/tail by chirality.
    long long count[3][2][4][2]{},borrow[3]{},depth[3]{},owners[7]{};
    int lim;
    void record(int n,int p,int e,const array<int,3>& chi){
        assert(n%p==0);long long v=n/p;assert(1LL*p*v==n);
        for(int d=0;d<3;d++){
            int a=d==2?27720*163:27720;
            int f=lim-1,t=n/a,r=n%a,br=r>f%a,bt=(f-n)/a,rr=(f-n)%a;
            assert(bt==f/a-t-br && 1LL*bt*a+rr==f-n && 1LL*t*a+r==n);
            int slot=t>0;
            count[d][slot][n%4][0]++;count[d][slot][n%4][1]+=chi[d];borrow[d]+=br;
        }
        depth[e==1?0:(e%2==0?1:2)]++;
        int j=p==2?0:p==3?1:p==5?2:p==7?3:p==11?4:p==13?5:6;owners[j]++;
    }
};
int main(int argc,char** argv){
    assert(argc==5);int M=atoi(argv[1]),c=atoi(argv[2]),lim=atoi(argv[3]);const char* stats=argv[4];
    mpfr_set_default_prec(160);Frame f(lim,M,"Fejer");f.w=I(c)/100;
    I tap=expi(f.w/2)+expi(-f.w/2);f.taps={I(1),-2*tap,2+tap*tap,-2*tap,I(1)};
    lagrange();vector<bool> composite(lim);composite[0]=composite[1]=true;
    for(int p=2;1LL*p*p<lim;p++)if(!composite[p])
        for(long long n=1LL*p*p;n<lim;n+=p)composite[n]=true;
    vector<Pulses> bins(M+2);
    Tally tally{};tally.lim=lim;
    auto addnode=[&](Pulses& z,const I& x,int k,const array<I,3>& mass){
        I l=logi(x),t=l/f.w-k,wt=2*f.w*l/sqrti(x);
        for(int s=0;s<4;s++){f.shape=names[s];
            I p=wt*f.bump(t),q=wt*f.bump(1-t);
            for(int d=0;d<3;d++){
                z[0][s][d]=z[0][s][d]+p*mass[d];
                z[1][s][d]=z[1][s][d]+q*mass[d];
            }
        }
    };
    auto boundary=[&](int j){
        if(!j)return 1;
        I x=expi(f.w*j/128);
        long a=mpfr_get_si(x.l,MPFR_RNDU), b=mpfr_get_si(x.h,MPFR_RNDU);assert(a==b);
        return static_cast<int>(a);
    };
    unsigned long long nonempty=0, interpolated=0;
    int begin=1;
    for(int h=0;h<128*(M+2);h++){
        int end=boundary(h+1),len=end-1-begin,k=h/128;
        if(len<0){begin=end;continue;}
        auto& z=bins[k];Moments sum{};int num=0;
        for(int p=begin;p<end;p++){
            if(composite[p])continue;
            array<int,3> chi{1,isign(p,1),isign(p,2)};tally.record(p,p,1,chi);
            num++;
            if(len<48){array<I,3> mass{I(1),I(chi[1]),I(chi[2])};addnode(z,I(p),k,mass);continue;}
            Z power=1;unsigned long delta=p-begin;
            for(int j=0;j<nodes;j++){
                sum[0][j]+=power;
                for(int d=1;d<3;d++){if(chi[d]==1)sum[d][j]+=power;else if(chi[d]==-1)sum[d][j]-=power;}
                if(j<order)power*=delta;
            }
        }
        if(num)nonempty++;
        if(len>=48&&num){
            // Each branch is polynomial or trigonometric-polynomial in log(x)/w.
            // On |z-x| <= x/8 its continuation is bounded by 10^9(1+log(end))/sqrt(begin)
            // for .08 <= w <= .12. Cauchy's estimate cancels the interpolation factorial.
            assert(c>=8&&c<=12 && len*1000LL<=begin);
            I remainder=I(num)*1e9*(1+logi(end))/sqrti(begin)*power(I(8)*len/begin,nodes);
            Z length=len;array<Z,nodes> scale{};
            for(int j=0;j<nodes;j++){
                Z aa,bb;mpz_ui_pow_ui(aa.get_mpz_t(),order,j);mpz_ui_pow_ui(bb.get_mpz_t(),len,order-j);
                scale[j]=aa*bb;
            }
            for(auto &row:sum)for(int j=0;j<nodes;j++)row[j]*=scale[j];
            for(int j=0;j<nodes;j++){
                Z fac1,fac2;mpz_fac_ui(fac1.get_mpz_t(),j);mpz_fac_ui(fac2.get_mpz_t(),order-j);
                Z den=fac1*fac2*scale[0];if((order-j)%2)den=-den;
                array<I,3> mass;
                for(int d=0;d<3;d++){
                    Z total=0;
                    for(int i=0;i<nodes;i++)total+=coefs[j][i]*sum[d][i];
                    mass[d]=zi(total)/zi(den);
                }
                I node=I(begin)+I(len)*j/order;
                addnode(z,node,k,mass);
            }
            for(auto& both:z)for(auto& shape:both)for(auto& v:shape)v=widen(v,remainder);
            interpolated++;
        }
        begin=end;
    }
    assert(begin==lim);
    for(int p=2;1LL*p*p<lim;p++)if(!composite[p]){
        long long n=1LL*p*p; int e=2;
        for(;n<lim;n*=p,e++){
            I zz=logi(n)/f.w;long k=mpfr_get_si(zz.l,MPFR_RNDD);assert(k==mpfr_get_si(zz.h,MPFR_RNDD));
            array<I,3> mass;array<int,3> chi;
            for(int d=0;d<3;d++){int b=isign(p,d);chi[d]=e%2?b:b*b;mass[d]=I(chi[d])/e;}
            tally.record(n,p,e,chi);addnode(bins[k],I(n),k,mass);
        }
    }
    for(int s=0;s<4;s++)for(int j=0;j<M;j++){
        array<I,3> row;
        for(int k=std::max(0,j-3);k<=std::min(M+1,j+2);k++)for(int sg:{-1,1}){
            int m=k+sg*j;
            for(int d=0;d<3;d++){
                if(-2<=m&&m<=2)row[d]=row[d]+f.taps[m+2]*bins[k][0][s][d]/2;
                if(-2<=m+1&&m+1<=2)row[d]=row[d]+f.taps[m+3]*bins[k][1][s][d]/2;
            }
        }
        for(auto& v:row)print(v);std::cout<<'\n';
    }
    std::ofstream out(stats);
    out<<nonempty<<' '<<interpolated<<'\n';
    for(int d=0;d<3;d++){out<<tally.borrow[d];for(const auto& tail:tally.count[d])for(const auto& lane:tail)out<<' '<<lane[0]<<' '<<lane[1];out<<'\n';}
    for(auto v:tally.depth)out<<v<<' ';out<<'\n';for(auto v:tally.owners)out<<v<<' ';out<<'\n';
}
