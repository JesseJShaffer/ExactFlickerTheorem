#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using N=uint64_t;using Z=__int128;using V=std::vector<unsigned>;
constexpr Z SCALE=Z(1)<<80;
std::string dec(Z n){if(n<0)return "-"+dec(-n);std::string s;do{s+=char('0'+n%10);n/=10;}while(n);std::reverse(s.begin(),s.end());return s;}
N rt(N n){N a=0,b=n+1;while(b-a>1){N m=(a+b)/2;if(m<=n/m)a=m;else b=m;}return a;}
struct Mass{Z count=0,lo=0,hi=0;void add(Z n,Z w,Z coeff=1){count+=coeff;lo+=coeff*(w+(coeff<0));hi+=coeff*(w+(coeff>0));}void print()const{std::cout<<' '<<dec(count)<<' '<<dec(lo)<<' '<<dec(hi);}};
constexpr int fields=28;
using Columns=std::array<Mass,fields>;using Cells=std::array<std::array<Columns,2>,2>;
int rail(N a){switch(a%12){case 1:return 0;case 5:return 1;case 7:return 2;case 11:return 3;}return -1;}
int pairId(N a,N b){int x=rail(a),y=rail(b);assert(x>=0&&y>=0);if(x>y)std::swap(x,y);return x*(9-x)/2+y-x;}
int c4(N p){return p%4==1?0:1;}
int choose(int n,int k){if(n<k)return 0;int v=1;for(int j=1;j<=k;j++)v=v*(n-j+1)/j;return v;}
int joint(int a,int b){int s=a+b;int bon=s? -choose(s-1,5):1;return 9*bon+choose(a,2)*choose(b,2)*(s-5);}
struct Bank {std::vector<bool> prime;std::vector<unsigned> primes;Bank(int n):prime(n+1,true){prime[0]=prime[1]=false;for(int p=2;p<=n;p++)if(prime[p]){primes.push_back(p);if(p<=n/p)for(int i=p*p;i<=n;i+=p)prime[i]=false;}}};
void output(N E,N A,N y,const Cells& f,const char* stage){for(int z=0;z<2;z++)for(int c=0;c<2;c++){std::cout<<stage<<' '<<E<<' '<<A<<' '<<y<<' '<<z<<' '<<c;for(auto &x:f[z][c])x.print();std::cout<<'\n';}}
int main(int argc,char**argv){if(argc<4||(argc-2)%2)return 2;std::string mode=argv[1];N top=0;for(int i=2;i<argc;i+=2)top=std::max<N>(top,std::stoull(argv[i]));
 Bank source(top/2+1);N ymax=0;for(N p:source.primes){if(p*p*p*p>top){ymax=p;break;}}std::vector<uint8_t> small((top+2)/2);
 for(N p:source.primes){if(p<3)continue;if(p>2*ymax)break;for(N m=p;m<=top;m+=2*p)if(!small[m/2])small[m/2]=p;}
 std::vector<uint8_t> rank;std::vector<uint16_t> lpf;
 if(mode=="moment"){rank.resize((top+2)/2);for(N p:source.primes){if(p==2)continue;if(p*p>top)break;for(N m=p*p;m<=top;m+=2*p)++rank[m/2];}assert(joint(3,3)==0);}
 if(mode=="truth"){lpf.resize((top+2)/2);for(N p:source.primes){if(p==2)continue;if(p*p>top)break;for(N m=p*p;m<=top;m+=2*p)if(!lpf[m/2])lpf[m/2]=p;}}
 std::vector<bool> previous;N lastE=0,lastA=0,lastY=0,twoBack=0;
 for(int i=2;i<argc;i+=2){N E=std::stoull(argv[i]),A=std::stoull(argv[i+1]),y=0;for(N p:source.primes)if(p*p*p*p>E){y=p;break;}N B=2*y;Cells f{};
 auto allowed=[&](N n,N cap){N a=small[n/2];return a==0||a>cap||a==n;};
 if(mode=="cap"){
   std::vector<bool> possible((E+4)/4);
   // Supply uses only lower one-arm source-prime rows and a truncated reflected head.
   for(N p:source.primes){if(p<3)continue;if(2*p>E)break;N n=E-p,v=small[n/2];if(v&&v<=y)continue;auto& g=f[p>=A][c4(p)];Z w=SCALE/(p*p);g[0].add(p,w);
    if(p<=5)g[1].add(p,w);if(v&&v<=B&&(n%(v*v)==0||!allowed(n/v,B)))g[4].add(p,w);}
   // A=q*t. q is a known source, t an integer in the reflected division window. No target label queried.
   for(N q:source.primes){if(q<=y)continue;if(q*q>=E-3)break;
    N t0=std::max(q+1,(E/2+q-1)/q);t0+=(t0%2==0);for(N t=t0;t<=(E-3)/q;t+=2){N p=E-q*t;if(p<3 || !source.prime[p] || !allowed(t,y))continue;
     auto& g=f[p>=A][c4(p)];Z w=SCALE/(p*p);g[2].add(p,w);
     if(t%q && allowed(t,B)){g[3].add(p,w);g[10+pairId(q,t)].add(p,w);possible[p/2]=true;}
    }}
   Cells adjacent{};N triple_checks=0;
   for(N p:source.primes){if(p<3)continue;if(2*p>E)break;Z w=SCALE/(p*p);
    if(possible[p/2])f[p>=A][c4(p)][7].add(p,w);
    if(lastE+2==E && 2*p<=lastE){
      N u=small[(lastE-p)/2],v=small[(E-p)/2];if((!u||u>lastY)&&(!v||v>y))adjacent[p>=lastA][c4(p)][22].add(p,w);
      if(previous[p/2]&&possible[p/2])adjacent[p>=lastA][c4(p)][25].add(p,w);
    }
    if(twoBack+4==E&&lastE+2==E&&2*p<=twoBack){N n=twoBack-p;assert(n%3==0||(n+2)%3==0||(n+4)%3==0);++triple_checks;}
   }
   if(lastE+2==E)output(lastE,lastA,y,adjacent,"adjcap");if(triple_checks)std::cout<<"triple "<<twoBack<<' '<<triple_checks<<'\n';previous.swap(possible);twoBack=lastE;lastA=A;lastE=E;lastY=y;
 }else if(mode=="fixed"){
    // Fixed GPF t. F34 enforces max(y,ceil((E/2)/t)-1) < q <= min(t-1,(E-3)/t).
    for(N t:source.primes){if(t<=y)continue;if(t>(E-3)/(y+1))break;
        N lo=std::max<N>(y+1,(E/2+t-1)/t),hi=std::min(t-1,(E-3)/t);if(lo>hi)continue;
        auto first=std::lower_bound(source.primes.begin(),source.primes.end(),lo),last=std::upper_bound(first,source.primes.end(),hi);
        for(auto it=first;it!=last;it++){N q=*it,p=E-q*t;f[p>=A][c4(p)][9].add(p,SCALE/(p*p));if(!source.prime[p])continue;f[p>=A][c4(p)][10+pairId(q,t)].add(p,SCALE/(p*p));}}
 }else if(mode=="moment"){
   for(N p=3;2*p<=E;p+=2){N n=E-p;if((small[n/2]&&small[n/2]<=y)||!allowed(p,y))continue;
    int a=rank[p/2],b=rank[n/2];assert(a<=3&&b<=3);Z w=SCALE/(p*p);auto& g=f[p>=A][c4(p)];g[5].add(p,w,joint(a,b));g[6].add(p,w);if(a==2&&b==2)g[21].add(p,w);}
 }else if(mode=="truth"){
   std::array<bool,10> sampled{};bool coupled=false;
   for(N p:source.primes){if(p<3)continue;if(2*p>E)break;N n=E-p,q=lpf[n/2];if(q&&q<=y)continue;
    auto& g=f[p>=A][c4(p)];Z w=SCALE/(p*p);g[0].add(p,w);
    if(!q){g[7].add(p,w);continue;}N t=n/q;
    if(t!=q&&!lpf[t/2]){g[8].add(p,w);int pair=pairId(q,t);g[10+pair].add(p,w);if(!sampled[pair]&&p>=A){std::cout<<"atom "<<E<<' '<<A<<' '<<pair<<' '<<p<<' '<<q<<' '<<t<<'\n';sampled[pair]=true;}}
    else if(t==q)g[20].add(p,w);else {
       g[9].add(p,w);N a=lpf[t/2],b=t/a;assert(a&&q<=a&&a<=b&&!lpf[b/2]);std::array<N,3> fac{q,a,b};int leaks=0;
       for(int j=0;j<3;j++){N u=fac[j],v=fac[(j+1)%3],w=fac[(j+2)%3];if(u==v||u==w||u>=v*w||std::min(v,w)<=B)continue;
          assert(u<=(E-3)/((B+1)*(B+1)));++leaks;}
       if(leaks){g[2].add(p,w);g[3].add(p,w,leaks);}
    }
    if(p<=5)g[21].add(p,w);
   }
   // Coupled adjacent shared p. Score the cases and certify disjoint odd source ownership.
   if(E+2<=top){for(N p:source.primes){if(p<3)continue;if(2*p>E)break;N n=E-p,m=n+2,q=lpf[n/2],r=lpf[m/2];
    N yn=y;if(yn*yn*yn*yn<=E+2){for(N w:source.primes)if(w*w*w*w>E+2){yn=w;break;}}
    if((q&&q<=y)||(r&&r<=yn))continue;auto& g=f[p>=A][c4(p)];Z w=SCALE/(p*p);g[22].add(p,w);assert(std::gcd(n,m)==1);
    bool one=q&&n/q!=q&&!lpf[(n/q)/2],two=r&&m/r!=r&&!lpf[(m/r)/2];if(one)g[23].add(p,w);if(two)g[24].add(p,w);if(one&&two){g[25].add(p,w);assert(q!=r);if(!coupled&&p>=A){std::cout<<"pairatom "<<E<<' '<<A<<' '<<p<<' '<<q<<' '<<n/q<<' '<<r<<' '<<m/r<<'\n';coupled=true;}}
    if(!q&&!r)g[26].add(p,w);if(one||two)g[27].add(p,w);
   }}
 }else return 2;output(E,A,y,f,mode.c_str());}
}
