// Independent absolute-coordinate progression receiver and prefix recursion.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using Z=__int128_t;using I=int64_t;using U=uint64_t;using A=std::array<Z,3>;using P=std::array<A,2>;
std::string print(Z v){if(v<0)return "-"+print(-v);if(v<10)return std::string(1,'0'+int(v));return print(v/10)+char('0'+int(v%10));}
struct Replay{
 int n,m,w,b,r,h,limit;U x,y;Z S;std::vector<int> ps;std::unordered_map<int,P> rows;
 std::unordered_map<U,A> memo,rail_cache;
 Replay(int n_,int m_,int w_,int mode):n(n_),m(m_),w(w_),b(mode==0?1:mode==1?2:4),r(mode==3?3:1),
   h(2*n*m+m*m-1),limit(h/b),x(U(n)*n),y(x+h),S(Z(x)*x*65536){
    std::vector<int> bank;
    for(int p=2;p<n+m;p++){bool prime=true;for(int k:bank){if(k>p/k)break;if(p%k==0){prime=false;break;}}
      if(prime){bank.push_back(p);if(w%p&&b%p)ps.push_back(p);}}
 }
 P price(int d,U from=0){
    assert(d>=1&&d<=limit);if(!from){auto got=rows.find(d);if(got!=rows.end())return got->second;}
    U lo=std::max(x+1,from);U a=(lo+d-1)/d,t=y/d;while(a<=t&&(a*d)%b!=U(r%b))++a;
    P v{};if(a>t)return v;
    if(b==1){auto sum=[](Z k){return k*(k+1)/2;};auto sum2=[](Z k){return k*(k+1)*(2*k+1)/6;};
      Z cnt=t-a+1, tot=Z(d)*(sum(t)-sum(a-1))-cnt*x;
      Z sums=Z(d)*d*(sum2(t)-sum2(a-1))-2*Z(x)*d*(sum(t)-sum(a-1))+cnt*Z(x)*x;
      U k=std::min(t,(x+U(h)/2)/d);Z left=k<a?0:k-a+1;
      Z mass=left?d*(sum(k)-sum(a-1))-left*x:0;
      v[0]={cnt,n*(2*mass+(cnt-left)*h-tot),h*tot-sums};
      for(U root=(n/d+1)*U(d);root<U(n+m);root+=d){U sq=root*root;if(sq<lo)continue;U u=sq-x;
        v[0][0]--;v[0][1]-=Z(n)*std::min(u,U(h)-u);v[0][2]-=Z(u)*(h-u);}
      v[1]=v[0];
    }else{
      std::array<Z,3> up{};
      auto add=[&](U v0,int sign){Z u=v0-x, den=Z(v0)*v0;
          A ns{S,S*u*(h-u),den};for(int k=0;k<3;k++){v[0][k]+=sign*(ns[k]/den);v[1][k]+=sign*((ns[k]+den-1)/den);}};
      for(U t0=a;t0<=t;t0+=b)add(t0*d,1);
      for(U k=(n/d+1)*U(d);k<U(n+m);k+=d){U sq=k*k;if(sq>=lo&&sq%b==U(r))add(sq,-1);}
    }
    if(!from)rows.emplace(d,v);return v;
 }
 A own(int d,int sign){
    if(w==1){auto v=price(d)[sign<0];for(auto&a:v)a*=sign;return v;}
    U id=U(d)*2+(sign>0);
    auto found=rail_cache.find(id);if(found!=rail_cache.end())return found->second;
    if(I(d)*6<=limit){
       A a=price(d)[0],b2=price(2*d)[0],b3=price(3*d)[0],b6=price(6*d)[0];
       for(int k=0;k<3;k++)a[k]=sign*(a[k]-b2[k]-b3[k]+b6[k]);
       rail_cache.emplace(id,a);return a;
    }
    // Exhaustively test truncated wheel polynomials on all six residues.
    const int ds[]={1,2,3,6},sg[]={1,-1,-1,1};A best{};bool set=false;
    for(int f=0;f<16;f++){bool admissible=true;A v{};
      for(int j=0;j<4;j++)if((f>>j&1)&&I(ds[j])*d>limit){admissible=false;break;}
      if(!admissible)continue;
      for(int k=0;k<6;k++){int val=0;for(int j=0;j<4;j++)if((f>>j&1)&&k%ds[j]==0)val+=sg[j];if(sign*(val-(std::gcd(k,6)==1))>0){admissible=false;break;}}
      if(!admissible)continue;
      for(int j=0;j<4;j++)if(f>>j&1){auto u=price(d*ds[j])[0];for(int k=0;k<3;k++)v[k]+=sign*sg[j]*u[k];}
      for(int k=0;k<3;k++)if(!set||v[k]>best[k])best[k]=v[k];set=true;
    }assert(set);rail_cache.emplace(id,best);return best;
 }
 A seeds(int d,int mask,int s){
    if(d>limit)return {};
    for(int i=8;i>=0;i--)if(mask>>i&1){if(I(d)*ps[i]<=limit)break;if(s>0)return {};mask^=1<<i;}
    if(!mask)return own(d,s);
    U key=(U(d)*512+mask)*2+(s>0);auto got=memo.find(key);if(got!=memo.end())return got->second;
    A best{};bool set=false;
    for(int i=8;i>=0;i--)if(mask>>i&1){int rem=mask^(1<<i);
       A base=seeds(d,rem,s),child=seeds(d*ps[i],rem,-s);
       for(int k=0;k<3;k++){Z a=base[k]+(s<0?std::max(Z(0),child[k]):child[k]);if(!set||a>best[k])best[k]=a;}set=true;
    }memo.emplace(key,best);return best;
 }
 A score(int d,int j,int mask,int s){
    if(d>limit)return {};if(s>0&&j>9&&I(d)*ps[j-1]>limit)return {};
    if(s>0&&mask&&I(d)*ps[31-__builtin_clz(unsigned(mask))]>limit)return {};
    A v=seeds(d,mask,s);
    int hi=std::upper_bound(ps.begin(),ps.begin()+j,limit/d)-ps.begin();
    for(int i=hi-1;i>=9;i--){int dd=d*ps[i];if(s<0&&i>9&&I(dd)*ps[i-1]>limit)continue;
       A child=score(dd,i,mask,-s);for(int k=0;k<3;k++)v[k]+=s<0?std::max(Z(0),child[k]):child[k];}
    return v;
 }
 A cap(int p){
    const int qs[]={2,3,5,7,11,13,17,19,23,29,31};int budget=limit/p;
    std::unordered_map<int,P> vals;
    auto at=[&](int e){if(b>1&&e%2==0)return P{};assert(e<=budget);auto it=vals.find(e);if(it==vals.end())it=vals.emplace(e,price(p*e,p>n?U(p)*p:0)).first;return it->second;};
    A best;best.fill(Z(1)<<125);
    if(budget==0){assert(b>1&&p<=h);U first=x/p+1;int stride=2*p<=h?2:1;
      if(stride==2&&first%2==0)++first;best={};for(U t=first;t<=y/p;t+=stride){U a=t*p,off=a-x;
        bool square=false;for(U k=n+1;k<U(n+m);k++)if(k*k==a){square=true;break;}if(square)continue;
        Z den=Z(a)*a;best[0]+=(S+den-1)/den;best[1]+=(S*off*(h-off)+den-1)/den;++best[2];
      }return best;}
    for(int wh=0,prod=1;wh<=6&&prod<=(b==1?budget:2*budget);wh++,prod*=qs[wh-1]){
      if(wh&&qs[wh-1]>=p)break;
      // For an odd lane the even half of a wheel polynomial is zero.
      int testprod=(b>1&&wh?prod/2:prod);if(testprod>budget)break;
      auto unit=[&](int t){P h{};for(int msk=0;msk<(1<<wh);msk++){int e=t,sg=1;
        for(int qi=0;qi<wh;qi++)if(msk>>qi&1){e*=qs[qi];sg=-sg;}
        if(b>1&&e%2==0)continue;P a=at(e);for(int j=0;j<2;j++)for(int k=0;k<3;k++)h[j][k]+=sg*a[sg>0?j:1-j][k];
      }return h;};
      auto update=[&](A a,int D){for(int k=0;k<3;k++){Z t;if(b!=1&&k<2)t=(a[k]+D-1)/D;else{int lat=b==1&&k==1?n:1;t=(a[k]/(D*lat))*lat;}best[k]=std::min(best[k],t);}};
      P C=unit(1);update(C[1],1);
      for(int last=wh;last<11&&qs[last]<p;last++){
        if(I(qs[last])*testprod>budget)break;
        P one=unit(qs[last]);A v{};for(int k=0;k<3;k++)v[k]=C[1][k]-one[0][k];update(v,1);
        for(int D:{2,4,6}){
          if(last-wh+1<D)continue;I largest=testprod;for(int j=0;j<D;j++)largest*=qs[last-j];if(largest>budget)continue;
          int T=D*(D+1)/2;A numerator{};for(int s=0;s<(1<<(last-wh+1));s++){int deg=__builtin_popcount(unsigned(s));if(deg>D)continue;
            int e=1;for(int u=0;u<=last-wh;u++)if(s>>u&1)e*=qs[wh+u];P h=unit(e);
            int c=(deg&1?-1:1)*(deg<D-1?T:deg<D?T-1:D*(D-1)/2);
            for(int k=0;k<3;k++)numerator[k]+=c*h[c>0][k];
          }update(numerator,T);
        }
      }
    }return best;
 }
 // Reconstruct the chosen K9 lower polynomial on W=1 as signed divisors.
 using Coeff=std::map<int,int>;
 void seed_terms(int d,int mask,int sign,int objective,Coeff& coeff){
    if(d>limit)return;
    for(int i=8;i>=0;i--)if(mask>>i&1){if(I(d)*ps[i]<=limit)break;if(sign>0)return;mask^=1<<i;}
    if(!mask){coeff[d]+=sign;return;}
    Z goal=seeds(d,mask,sign)[objective];
    for(int i=8;i>=0;i--)if(mask>>i&1){int rem=mask^(1<<i);
       Z left=seeds(d,rem,sign)[objective],child=seeds(d*ps[i],rem,-sign)[objective];
       if(goal!=left+(sign<0?std::max(Z(0),child):child))continue;
       seed_terms(d,rem,sign,objective,coeff);
       if(sign>0||child>0)seed_terms(d*ps[i],rem,-sign,objective,coeff);
       return;
    }std::abort();
 }
 void signed_terms(int d,int before,int mask,int sign,int k,Coeff& coeff){
    if(d>limit||(sign>0&&((before>9&&I(d)*ps[before-1]>limit)||(mask&&I(d)*ps[31-__builtin_clz(unsigned(mask))]>limit))))return;
    seed_terms(d,mask,sign,k,coeff);
    for(int i=9;i<before;i++){I child=I(d)*ps[i];if(child>limit)break;
       if(sign<0&&i>9&&child*ps[i-1]>limit)break;
       if(sign>0||score(child,i,mask,-sign)[k]>0)signed_terms(child,i,mask,-sign,k,coeff);
    }
 }
 void witness(int z){
    assert(w==1);for(int k=0;k<3;k++){
      Coeff c;for(int i=0;i<int(ps.size())&&ps[i]<=z;i++){
         memo.clear();if(i<9){c.clear();signed_terms(1,9,(1<<(i+1))-1,1,k,c);}
         else signed_terms(ps[i],i,511,-1,k,c);
      }
      std::cout<<"basis "<<k;for(auto [d,v]:c)if(v)std::cout<<" "<<d<<" "<<v;std::cout<<"\n";
    }
 }
 void run(int z){
    A total{},lower{},up{},pure{};for(int i=0;i<int(ps.size());i++){
       int p=ps[i];memo.clear();A debit{};
       if(i<9)total=score(1,9,(1<<(i+1))-1,1);else if(p>limit){debit=cap(p);for(int j=0;j<3;j++)total[j]-=debit[j];}else{A a=score(p,i,511,-1);for(int j=0;j<3;j++){total[j]+=a[j];debit[j]=-a[j];}}
       if(p<=z)lower=total;
       else {A v=cap(p);for(int k=0;k<3;k++){up[k]+=std::min(v[k],debit[k]);pure[k]+=v[k];}}
    }
    for(auto ar:{lower,up,pure,total})for(auto a:ar)std::cout<<print(a)<<" ";std::cout<<"\n";
 }
};
int main(int argc,char**argv){assert(argc==6||argc==7);Replay r(std::stoi(argv[1]),std::stoi(argv[2]),std::stoi(argv[3]),std::stoi(argv[4]));if(argc==7)r.witness(std::stoi(argv[5]));else r.run(std::stoi(argv[5]));}
