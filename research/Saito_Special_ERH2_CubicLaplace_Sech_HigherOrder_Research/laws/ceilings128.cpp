// Independent 128-significand-bit receiver: Euler-transformed eta and directed MPFR.
// The machine image supplies the MPFR 4.x shared library and GMP's ABI.
#include "directed128.hpp"
V zeta(const A&s,int j,bool small){
 int d=j+2,N=152;V out(d);
 if(small){
  std::vector<V> dif(d,V(N));
  for(int n=1;n<=N;n++){A l=f(n,mpfr_log),v=f(-s*l,mpfr_exp);for(int k=0;k<d;k++){dif[k][n-1]=v;v=v*(-l)/(k+1);}}
  for(int k=0;k<d;k++){A y=half;for(int m=N;m;m--){out[k]=out[k]+y*dif[k][0];for(int i=0;i<m-1;i++)dif[k][i]=dif[k][i]-dif[k][i+1];y=y*half;}
    out[k]=out[k]+sym(2*pwr(A(10),k)/pwr(A(2),N));}
  V den(d),result(d);A q=f((1-s)*lg2,mpfr_exp);den[0]=1-q;
  for(int k=1;k<d;k++)den[k]=-q*pwr(-lg2,k)/fact(k);
  for(int k=0;k<d;k++){A v=out[k];for(int i=1;i<=k;i++)v=v-den[i]*result[k-i];result[k]=v/den[0];}return result;
 }
 // Here s>=12, k<=2. All integrands decrease for n>=256.
 const int J=256;A L=f(J,mpfr_log),base=f((1-s)*L,mpfr_exp);
 for(int n=1;n<=J;n++){A l=f(n,mpfr_log),v=f(-s*l,mpfr_exp);for(int k=0;k<d;k++){out[k]=out[k]+v;v=v*(-l)/(k+1);}}
 for(int k=0;k<d;k++){A t=0;for(int i=0;i<=k;i++)t=t+pwr(L,k-i)/(fact(k-i)*pwr(s-1,i+1));out[k]=out[k]+sym(base*t);}
 return out;
}
V Z(const A&s,int j,bool small=true){auto v=zeta(s,j,small);V r(j+1),out(j+1);
 for(int k=0;k<=j;k++){A w=-(k+1)*v[k+1];for(int i=0;i<k;i++)w=w-r[i]*v[k-i];r[k]=w/v[0];out[k]=((k%2)?-1:1)*fact(k)*r[k];}return out;}
A psi(const A&s,int d){
 int sh=192;A x=s+sh;int sign=d%2?-1:1;
 A p=d==0?f(x,mpfr_log):-sign*fact(d-1)/pwr(x,d);
 p=p-sign*fact(d)/(2*pwr(x,d+1));
 long Bn[]={1,-1,1,-1,5,-691,7,-3617,43867};long Bd[]={6,30,42,30,66,2730,6,510,798};
 for(int k=1;k<=9;k++){A b=A(Bn[k-1])/Bd[k-1],r=1;for(int j=0;j<d;j++)r=r*(2*k+j);
 A v=b*sign*r/(2*k*pwr(x,2*k+d));p=(k==9)?p+sym((sign<0)?-v:v):p-v;}
 for(int i=0;i<sh;i++)p=p-sign*fact(d)/pwr(s+i,d+1);
 return p;
}
using Row=std::array<A,4>;
Row poly(A a,int m){A s=a+half;auto z=Z(s,m-1);
 A v=m==2?A(2):m==3?A(8)/3:A(16)/5,arch=0,sup=0;
 std::vector<A> c={1,1,(m==3?A(1)/3:A(2)/5),A(1)/15};
 for(int k=0;k<m;k++){sup=sup+c[k]*pwr(a,k)*z[k];arch=arch+c[k]*pwr(-a,k)*psi(s,k);}
 return {v/a,2*v*pwr(a,2*m-1)/pwr(a*a-half*half,m),arch,sup};}
std::string tick(C x,int mode){mpz_class z;mpfr_get_z(z.get_mpz_t(),x,mode);return z.get_str();}
void row(std::string n,const Row& v,bool limit=false){
 for(int mult=1;mult<=(limit?1:2);mult++)for(int count=1;count<=2;count++){
 A logd=2*(count*v[0]-v[1]-v[2]+mult*v[3]+f(2*pi,mpfr_log));
 A t=f(logd,mpfr_exp)*1000000;
 std::cout<<n<<" "<<mult<<" "<<count<<" "<<tick(&t.l,dn)<<" "<<tick(&t.h,up)<<"\n";
 }}
int main(){
 row("K2",poly(f(half,mpfr_sqrt),2));row("K3",poly(1,3));row("K4",poly(f(1+f(half,mpfr_sqrt),mpfr_sqrt),4));
 A su=0;for(int j=0;j<47;j++)su=su+2*Z(2*j+1+half,1,j<6)[1];
 su=su+sym(16/pwr(A(2),95));row("USINH",{pi*pi/4,pi*pi,2*cn(mpfr_const_catalan)-eu-1-2*lg2,su});
 row("K1_limit",{2,0,-eu,-eu-1},true);
 A res=-2*eu;for(int j=1;j<=64;j++)res=res+2*(j%2?-1:1)*Z(1+j,0,j<11)[0];
 res=res+sym(16/pwr(A(2),66));row("SECH1_limit",{pi,0,-eu-lg2,res},true);
 int a,m;while(std::cin>>a>>m){A t=A(a)/100,mu=A(m)/1000000;auto u=poly(t,2),v=poly(t,3);Row sum;
 for(int i=0;i<4;i++)sum[i]=(1-mu)*u[i]+mu*v[i];row("mix"+std::to_string(a),sum);}
}
