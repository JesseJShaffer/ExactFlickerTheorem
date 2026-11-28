// Directed MPFR rectangles for the compact explicit formula. Both precisions
// use the same dyadic panels; the Python consumer intersects independent boxes.
#include <mpfr.h>
#include <gmp.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using std::vector;
constexpr auto dn=MPFR_RNDD, up=MPFR_RNDU;
struct I{
    mpfr_t l,h;
    I(double n=0){mpfr_init(l);mpfr_init(h);mpfr_set_d(l,n,dn);mpfr_set_d(h,n,up);}
    I(const I& v):I(){mpfr_set(l,v.l,dn);mpfr_set(h,v.h,up);}
    I(I&& v) noexcept:I(){mpfr_swap(l,v.l);mpfr_swap(h,v.h);}
    I& operator=(I v){mpfr_swap(l,v.l);mpfr_swap(h,v.h);return *this;}
    ~I(){mpfr_clear(l);mpfr_clear(h);}
};
I operator+(const I&a,const I&b){I c;mpfr_add(c.l,a.l,b.l,dn);mpfr_add(c.h,a.h,b.h,up);return c;}
I operator-(const I&a,const I&b){I c;mpfr_sub(c.l,a.l,b.h,dn);mpfr_sub(c.h,a.h,b.l,up);return c;}
I operator-(const I&a){return I(0)-a;}
I operator*(const I&a,const I&b){
    I c;mpfr_t tmp;mpfr_init(tmp);
    mpfr_mul(c.l,a.l,b.l,dn);mpfr_mul(c.h,a.l,b.l,up);
    for(auto x:{a.l,a.h})for(auto y:{b.l,b.h}){
        mpfr_mul(tmp,x,y,dn);mpfr_min(c.l,c.l,tmp,dn);
        mpfr_mul(tmp,x,y,up);mpfr_max(c.h,c.h,tmp,up);
    }
    mpfr_clear(tmp);return c;
}
I operator/(const I&a,const I&b){
    assert(mpfr_sgn(b.l)>0 || mpfr_sgn(b.h)<0);
    I r;mpfr_ui_div(r.l,1,b.h,dn);mpfr_ui_div(r.h,1,b.l,up);return a*r;
}
I positive(const I&a){I b;mpfr_max(b.l,b.l,a.l,dn);mpfr_max(b.h,b.h,a.h,up);return b;}
I absval(const I&a){
    if(mpfr_sgn(a.l)>=0)return a;
    if(mpfr_sgn(a.h)<=0)return -a;
    I v=-a;I r;mpfr_max(r.h,v.h,a.h,up);return r;
}
I expi(const I&x){I r;mpfr_exp(r.l,x.l,dn);mpfr_exp(r.h,x.h,up);return r;}
I logi(const I&x){I r;mpfr_log(r.l,x.l,dn);mpfr_log(r.h,x.h,up);return r;}
I sqrti(const I&x){I r;mpfr_sqrt(r.l,x.l,dn);mpfr_sqrt(r.h,x.h,up);return r;}
I power(const I&x,int n){if(n==0)return 1;if(n==1)return x;I a=power(x,n/2);return n%2?a*a*x:a*a;}
I trig(const I&x,bool sine){
    // Point evaluation plus the real Lipschitz bound on the input rectangle.
    I r;auto f=sine?mpfr_sin:mpfr_cos;f(r.l,x.l,dn);f(r.h,x.l,up);
    I width;mpfr_sub(width.h,x.h,x.l,up);
    mpfr_sub(r.l,r.l,width.h,dn);mpfr_add(r.h,r.h,width.h,up);return r;
}
I pi(){I r;mpfr_const_pi(r.l,dn);mpfr_const_pi(r.h,up);return r;}
I widen(const I&x,const I&e){I a;mpfr_sub(a.l,x.l,e.h,dn);mpfr_add(a.h,x.h,e.h,up);return a;}
void print(const I&x){
    mpz_t scale,a,b;mpz_inits(scale,a,b,nullptr);mpz_ui_pow_ui(scale,10,26);
    I z;mpfr_mul_z(z.l,x.l,scale,dn);mpfr_mul_z(z.h,x.h,scale,up);
    mpfr_get_z(a,z.l,dn);mpfr_get_z(b,z.h,up);gmp_printf(" %Zd %Zd",a,b);
    mpz_clears(scale,a,b,nullptr);
}
struct Rule{I node,weight;};
vector<Rule> rule(){
    // Brackets imported as decimal integers over a common power of two.
    vector<Rule> rows;
    for(int i=0;i<8;i++){
        std::string a,b,c,d;std::cin>>a>>b>>c>>d;assert(std::cin);
        auto unpack=[](std::string a,std::string b){
            I t;mpfr_set_str(t.l,a.c_str(),10,dn);mpfr_set_str(t.h,b.c_str(),10,up);
            mpfr_div_2ui(t.l,t.l,160,dn);mpfr_div_2ui(t.h,t.h,160,up);return t;
        };rows.push_back({unpack(a,b),unpack(c,d)});
    }
    return rows;
}
struct Frame{
    int M,H;std::string shape;I w,pi0,mean;std::array<I,5> taps;
    vector<Rule> nodes;
    Frame(int H,int M,std::string s):M(M),H(H),shape(s),w(logi(H)/(M+2)),pi0(pi()),nodes(rule()){
        I c=expi(w/2)+expi(-w/2);taps={I(1),-2*c,2+c*c,-2*c,I(1)};
        mean=s=="Fejer"?I(1)/3:s=="Hann"?I(3)/8:s=="Sonine"?I(8)/15:I(151)/1260;
    }
    I bump(const I&x) const{
        I v=absval(x); if(mpfr_cmp_ui(v.l,1)>=0)return 0;
        if(mpfr_cmp_ui(v.h,1)>0)mpfr_set_ui(v.h,1,up);
        I u=1-v;
        if(shape=="Fejer")return (power(u,3)-4*power(positive(.5-v),3))*2/3;
        if(shape=="Hann"){I a=2*pi0*u;return u*(2+trig(a,false))/8-3*trig(a,true)/(16*pi0);}
        if(shape=="Sonine")return I(8)/15*power(u,3)*(5-5*u+u*u);
        I ans;int cs[]={1,-8,28,-56};
        for(int j=0;j<4;j++)ans=ans+cs[j]*power(positive(4*u-j),7);
        return ans/(4*5040);
    }
    I corr(const I&t) const{
        I z;
        for(int i=-2;i<=2;i++){
            I x=t-i;
            if(mpfr_cmp_si(x.l,1)<0 && mpfr_cmp_si(x.h,-1)>0)z=z+taps[i+2]*bump(x);
        }
        return z;
    }
};
struct Node{I coeff,z;};
int main(int argc,char**argv){
    assert(argc==5);int H=atoi(argv[1]),M=atoi(argv[2]);
    mpfr_set_default_prec(atoi(argv[4]));Frame f(H,M,argv[3]);
    vector<std::array<I,4>> atom(M);vector<I> G(M);
    vector<std::array<I,2>> arch(M);
    vector<bool> composite(H);
    int Ds[]={1,-4,12,-163};mpz_t aa,bb;mpz_inits(aa,bb,nullptr);
    for(int p=2;p<H;p++)if(!composite[p]){
        for(long long n=1LL*p*p;n<H;n+=p)composite[n]=true;
        for(long long n=p,e=1;n<H;n*=p,e++){
            I z=logi(n)/f.w;long k=mpfr_get_si(z.l,MPFR_RNDD);
            assert(k==mpfr_get_si(z.h,MPFR_RNDD));
            I t=z-k,a=f.bump(t),b=f.bump(1-t),weight=2*f.w*logi(p)/sqrti(n);
            int chars[4];for(int d=0;d<4;d++){
                mpz_set_si(aa,Ds[d]);mpz_set_ui(bb,p);
                int s=mpz_kronecker(aa,bb);chars[d]=e%2?s:s*s;
            }
            // Both signs of the lag enter the real, symmetric pencil.
            for(int j=std::max(0L,k-2);j<=std::min(long(M-1),k+3);j++){
                I y;
                for(int side:{-1,1}){
                    long m=k+side*j;
                    if(-2<=m && m<=2)y=y+f.taps[m+2]*a;
                    if(-2<=m+1 && m+1<=2)y=y+f.taps[m+3]*b;
                }
                y=y*weight/2;
                for(int d=0;d<4;d++)atom[j][d]=atom[j][d]+chars[d]*y;
            }
        }
    }
    mpz_clears(aa,bb,nullptr);
    vector<Node> stencil;
    for(int k=-192;k<192;k++)for(auto &node:f.nodes){
        I t=(I(k)+.5+node.node/2)/64;
        stencil.push_back({-f.w*f.w*f.corr(t)*node.weight/128,expi(-f.w*t/2)});
    }
    I gamma;mpfr_const_euler(gamma.l,dn);mpfr_const_euler(gamma.h,up);
    I psi=-gamma-3*logi(2)-logi(f.pi0);
    const double tiny=std::ldexp(1.,-42);
    const I quad=I(1)/(17.*12870.*12870.);
    for(int j=0;j<M;j++){
        I g0=j<3?f.taps[j+2]*f.mean:I(0);G[j]=f.w*g0;
        I err;
        if(j>=4){
            I shift=expi(-f.w*j/2);
            for(auto &n:stencil){
                I z=n.z*shift;I z2=z*z;
                I v=n.coeff*z/(1-z2*z2);
                arch[j][0]=arch[j][0]+v;arch[j][1]=arch[j][1]+v*z2;
            }
            I l=j-3;
            err=6*I(1e8)*f.w*(1+f.w*l)/l*power(I(1)/8,16)*quad;
        }else{
            double l=tiny;
            while(l<j+3){
                // Every panel boundary and knot is exactly dyadic.
                double h=std::min({double(j+3),(std::floor(4*l)+1)/4,l+std::min(l/16,1./64)});
                I mid=(I(l)+I(h))/2,half=(I(h)-I(l))/2;
                for(auto &node:f.nodes){
                    I t=mid+half*node.node;
                    I y=(f.corr(t-j)+f.corr(t+j))/2;
                    I z=expi(-f.w*t/2),z2=z*z;
                    I v=node.weight*half*2*f.w*f.w*(g0-y)*z/(1-z2*z2);
                    arch[j][0]=arch[j][0]+v;arch[j][1]=arch[j][1]+v*z2;
                }
                I ratio=(I(h)-l)/std::min(l/2,.125);
                err=err+(I(h)-l)*I(1e8)*f.w*(1+f.w*l)/l*power(ratio,16)*quad;
                l=h;
            }
            err=err+8192*f.w*tiny*tiny;
            if(j<3)for(int b=0;b<2;b++){
                I y=f.w*(j+3),v=expi(-(b?1.5:.5)*y),r=expi(-2*y),a=b?.75:.25,total;
                int k=0;
                while(mpfr_cmp_d(v.h,1e-23)>0){total=total+v/(a+k);v=v*r;k++;}
                I tail=v/((a+k)*(1-r));mpfr_set_zero(tail.l,0);
                arch[j][b]=arch[j][b]+G[j]*(total+tail);
            }
        }
        print(G[j]);
        for(int d=0;d<4;d++){
            bool odd=Ds[d]<0;
            I v=widen(arch[j][odd],err)+G[j]*(psi+(odd?f.pi0:-f.pi0)/2+logi(std::abs(Ds[d])))-atom[j][d];print(v);
        }
        std::cout<<"\n";
    }
}

