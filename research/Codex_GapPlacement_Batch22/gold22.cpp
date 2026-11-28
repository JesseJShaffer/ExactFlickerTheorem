#include "sources22.hpp"
#include <fstream>
#include <numeric>
#include <string>
#include <cstdlib>
#include <fcntl.h>
#include <sys/stat.h>
#include <sys/mman.h>
#include <unistd.h>
struct State{
 W remaining, greatest=1;
 U first=0,depth_hash=0;
 unsigned one=0,even=0,odd=0,deep=0,omega=0;
};
struct Sheet{int mult;int64_t offset;U n,cut;W lo;std::vector<State> rows;};
static U root(W x){U r=sqrt((long double)x);while(W(r+1)*(r+1)<=x)++r;while(W(r)*r>x)--r;return r;}
static void factor(State& v,W p,int e){
 assert(v.greatest<p);
 v.greatest=p;v.omega+=e;v.one+=(e==1);v.even+=(e%2==0);v.odd+=(e>=3&&e%2);v.deep+=(e>=5&&e%2);
 v.depth_hash=(v.depth_hash^U(p)^(U(p>>64)*257+e))*1099511628211ULL;
}
static U fine(const State& v){
 U k=v.one,e=v.even,c=v.odd,sq=v.omega-k-3*c;
 if(!e&&!c)return k==1?1:2;
 if(!k&&!c)return e==1?(sq==2?3:4):5;
 if(!k&&!e)return c==1?(!v.deep?6:(sq==2?7:8)):9;
 if(!c)return 10;if(!e)return 11;if(!k)return 12;return 13;
}
int main(int argc,char**argv){
 if(argc!=5)return 1;
 std::ifstream f(argv[1]);int n;U limit,midcut;f>>n>>limit>>midcut;
 W x=1;for(int k=2;k<=n;k++)x*=k;x/=8;
 std::vector<Sheet> ss;int m;int64_t off;U cnt;
 while(f>>m>>off>>cnt){W lo=(W(m)*x)+off;Sheet s{m,off,cnt,root(lo+2*(cnt-1)),lo,{}};
  s.rows.resize(cnt);for(U j=0;j<cnt;j++)s.rows[j].remaining=lo+2*j;ss.push_back(std::move(s));}
 int fd=open(argv[2],O_RDONLY);struct stat st;assert(fd>=0&&fstat(fd,&st)==0);
 auto g=(const unsigned char*)mmap(nullptr,st.st_size,PROT_READ,MAP_PRIVATE,fd,0);
 assert(g!=MAP_FAILED);U prev=1,p=1,lo=0,hi=0,start=0,ps=0;
 std::ofstream stages(argv[4]);const U den=1000000000000000000ULL,two=2*den;
 auto close=[&](){if(start)stages<<start<<" "<<prev<<" "<<lo<<" "<<hi<<" "<<ps<<"\n";start=lo=hi=ps=0;};
 for(U j=0;j<U(st.st_size);){
  unsigned gap=g[j++];if(gap==255){gap=g[j]+256u*g[j+1];j+=2;}
  p+=2*gap;if(p>limit)break;
  if(p>29){
     U debit=two/p,up=debit+(two%p!=0);
     if(start && ((p>midcut&&prev<=midcut)||hi+up>den/2)){
       if(p<=midcut || prev>midcut)assert(lo+debit>den/2);
       close();
     }
     if(!start)start=p;lo+=debit;hi+=up;ps++;
  }
  prev=p;
  U rem=wide_mod(x,p),r2=2*rem; if(r2>=p)r2-=p;
  U r3=r2+rem;if(r3>=p)r3-=p;U r4=2*r2;if(r4>=p)r4-=p;
  U r5=r4+rem;if(r5>=p)r5-=p;U r8=r4*2;if(r8>=p)r8-=p;
  for(auto& s:ss){
    if(p>s.cut)continue;
    int64_t r=int64_t(s.mult==0?0:s.mult==3?r3:s.mult==5?r5:r8)+s.offset;
    if(p<50000000){r%=int64_t(p);if(r<0)r+=p;}
    else{if(r<0)r+=p;if(U(r)>=p)r-=p;}
    U diff=r?p-r:0;
    for(U i=(diff+(diff%2)*p)/2;i<s.n;i+=p){
      auto &v=s.rows[i];W addr=s.lo+2*i;if(W(p)*p>addr)continue;
      assert(v.remaining%p==0);
      if(!v.first)v.first=p;
      int e=0;do{v.remaining/=p;e++;}while(v.remaining%p==0);
      factor(v,p,e);
    }
  }
 }
 close();assert(p>limit);
 std::ofstream out(argv[3],std::ios::binary);
 for(auto& s:ss)for(U i=0;i<s.n;i++){
    auto &v=s.rows[i];W a=s.lo+2*i;
    if(v.remaining>1)factor(v,v.remaining,1);
    assert((v.first==0)==(v.omega==1));W owner=v.first?W(v.first):a,co=a/owner;
    for(U A:{840,2310})assert((a/A)*A+a%A==owner*co && a%owner==0);
    U pack[5]={v.first,U(v.greatest),U(v.greatest>>64),v.depth_hash,
               fine(v)|(U(v.omega)<<8)|(U(v.one+v.even+v.odd)<<16)};
    out.write((const char*)pack,sizeof(pack));
 }
 assert(out.good()&&stages.good());munmap((void*)g,st.st_size);::close(fd);
}
