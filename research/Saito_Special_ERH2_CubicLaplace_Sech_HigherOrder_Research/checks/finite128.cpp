// Finite targets and archimedean terms at 128 directed significand bits.
// Input family parameter x t. Four outward integer endpoints scaled by 10^22.
#include "../laws/directed128.hpp"
#include <map>
#include <algorithm>
A rational(std::string s){
 auto pt=s.find('.');
 if(pt!=std::string::npos){int d=s.size()-pt-1;s.erase(pt,1);s+="/1"+std::string(d,'0');}
 mpq_class q;if(q.set_str(s,10)!=0)throw std::domain_error("rational input");q.canonicalize();
 A z;mpfr_set_q(&z.l,q.get_mpq_t(),dn);mpfr_set_q(&z.h,q.get_mpq_t(),up);return z;
}
bool le(const A&a,const A&b){return mpfr_cmp(&a.h,&b.l)<=0;}
A harmonic(const A& angle,int(*fn)(M,C,int)){
 A z,w;mpfr_set(&w.h,&angle.h,up);mpfr_set(&w.l,&angle.l,dn);
 mpfr_sub(&z.h,&w.h,&w.l,up);mpfr_set(&z.l,&z.h,dn);
 A mid;mpfr_set(&mid.l,&angle.l,dn);mpfr_set(&mid.h,&angle.l,up);
 return f(mid,fn)+sym(z);
}
A transform(const std::string&k,const A&a,const A&x,const A&t){
 if(k=="SECH1"||k=="USINH"){
   A g=pi/(2*a),u=g*x,v=f(g*t,mpfr_exp),inv=1/v;
   A b=harmonic(u,mpfr_cos)*(v+inv)/2,c=harmonic(u,mpfr_sin)*(v-inv)/2,den=b*b+c*c;
   if(k=="SECH1")return g*b/den;
   return a*g*g*(b*b-c*c)/(den*den);
 }
 int m=std::stoi(k.substr(1));A U=a*a-x*x+t*t,V=2*x*t,den=U*U+V*V;
 A rr=1,ii=0;for(int j=0;j<m;j++){A nxt=rr*U-ii*V;ii=ii*U+rr*V;rr=nxt;}
 A c=m==1?A(1):m==2?A(2):m==3?A(8)/3:A(16)/5;
 return c*pwr(a,2*m-1)*rr/pwr(den,m);
}
A poly_psi(const A&s,int d){
 // Shift to s+40. First unused differentiated Bernoulli term bounds the remainder.
 int sh=40;A x=s+sh;int sign=d%2?-1:1;
 A p=d==0?f(x,mpfr_log):-sign*fact(d-1)/pwr(x,d);
 p=p-sign*fact(d)/(2*pwr(x,d+1));
 long bn[]={1,-1,1,-1,5,-691,7,-3617,43867};long bd[]={6,30,42,30,66,2730,6,510,798};
 for(int k=1;k<=9;k++){A b=A(bn[k-1])/bd[k-1],r=1;for(int j=0;j<d;j++)r=r*(2*k+j);
   A v=b*sign*r/(2*k*pwr(x,2*k+d));p=(k==9)?p+sym((sign<0)?-v:v):p-v;}
 for(int i=0;i<sh;i++)p=p-sign*fact(d)/pwr(s+i,d+1);
 return p;
}
struct Node{A w,t;};
struct Grid{std::vector<Node> nodes;A err;};
Grid make_grid(int Amax){
 // 21 equally spaced closed Newton–Cotes nodes. The symmetric rational
 // weights integrate degrees <=20 exactly. Error uses the interpolation product.
 constexpr long num[]={19470140241329,187926090380000,-389358194177500,1985969159340000,
 -6208948835889375,17019387776517504,-37389734671290000,68869287574320000,-105499014813701250,
 136324521798440000,-148192526607280936};
 const long den=1646485441080480;
 Grid g;A terminal=96,first=A(1)/(16*Amax);
 auto panel=[&](A l,A w,A maxf,A rad){
  // Maximum of |prod_{j=0..20}(v-j/20)| on [0,1] is at most 20!/20^21.
  g.err=g.err+w*maxf*pwr(w/rad,21)*(A(2432902008176640000L)/pwr(A(20),21));
  for(int i=0;i<=20;i++){A u=l+w*i/20;if(le(u,0))continue;
   A ex=f(-u/2,mpfr_exp);
   A wt=w*(A(num[std::min(i,20-i)])/den)*ex/(1-ex*ex);
   g.nodes.push_back({wt,u});}
 };
 panel(0,first,2*Amax,4*first);
 for(A base=first;!le(terminal,base);base=2*base){
  for(int j=0;j<8;j++){A left=base+base*j/8;if(le(terminal,left))break;
   A w=base/8;if(!le(left+w,terminal))w=terminal-left;
   // Uses a>=1/2, so 2/(a*left)<=4/left.
   A M=2*(4+4/left)/left;
   panel(left,w,M,left/2);}
 }
 g.err=g.err+4*f(-terminal/2,mpfr_exp);
 return g;
}
A arch(const std::string&k,const A&a){
 if(k[0]=='K'){
   int m=std::stoi(k.substr(1));A val=0;V cc={1,1,m==3?A(1)/3:A(2)/5,A(1)/15};
   for(int j=0;j<m;j++)val=val+cc[j]*pwr(-a,j)*poly_psi(a+half,j);
   return val;
 }
 int pw=1;while(!le(a,pw))pw*=2;
 static std::map<int,Grid> gs;if(!gs.count(pw))gs[pw]=make_grid(pw);auto&g=gs[pw];
 A ans=-eu-2*lg2;
 for(const auto&v:g.nodes){A au=a*v.t,e=f(-au,mpfr_exp),e2=e*e;
   A h=k=="SECH1"?2*e/(1+e2):2*au*e/(1-e2);
   ans=ans+v.w*(1-h);}
 return ans+sym(g.err);
}
std::string outtick(const LimbFloat&x,int r){mpz_class z;mpfr_get_z(z.get_mpz_t(),&x,r);return z.get_str();}
int main(){
 std::string k,aa,xx,tt;std::map<std::pair<std::string,std::string>,A> cache;
 const A scale=pwr(A(10),22);
 while(std::cin>>k>>aa>>xx>>tt){
  if(k=="US")k="USINH";if(k=="SECH")k="SECH1";
  A a=rational(aa),x=rational(xx),t=rational(tt),h,ar=0;
  if(k=="LOG2PI")h=f(2*pi,mpfr_log);else if(k=="LOG")h=f(a,mpfr_log);
  else{
    if(!(k=="K1"||k=="K2"||k=="K3"||k=="K4"||k=="USINH"||k=="SECH1"))return 3;
    h=transform(k,a,x,t);
    auto key=std::make_pair(k,aa);auto it=cache.find(key);
    if(it==cache.end())it=cache.emplace(key,arch(k,a)).first;
    ar=it->second;
  }
  A z=h*scale,v=ar*scale;
  std::cout<<outtick(z.l,dn)<<" "<<outtick(z.h,up)<<" "<<outtick(v.l,dn)<<" "<<outtick(v.h,up)<<"\n";
 }
}
