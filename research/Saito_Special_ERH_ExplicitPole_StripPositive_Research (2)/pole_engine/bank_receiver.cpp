// Native 128-bit directed receiver for both finite sums at each selected parameter.
#include <iostream>
#include <vector>
#include <array>
#include <cassert>
#include <cstdint>
#include <string>
using wide=__uint128_t;
using word=uint64_t;
constexpr word Q=word(1)<<52, mask=Q-1;
word checked(wide n){assert(n<=UINT64_MAX);return word(n);}
word up(wide n,word d){return checked((n+d-1)/d);}
wide read_wide(){std::string s;std::cin>>s;wide v=0;for(auto c:s){assert(c>='0'&&c<='9');v=v*10+(c-'0');}return v;}
struct Cell{int j;std::array<word,9> lo,hi;};
struct Ray{word l,r,rem;std::array<word,8>a,b;};
int main(){
 int nj;std::cin>>nj;
 while(nj--){
  int nb,nr;std::cin>>nb>>nr;
  std::vector<Cell> cells(nb);
  for(auto &c:cells){
   word count,addr;std::cin>>c.j>>count>>addr;
   for(unsigned r=0;r<9;r++){
    wide n=read_wide();
    wide err=(r+1)*count+up((wide(1)<<22)*count*64*(1+r*(c.j+1)),addr);
    c.lo[r]=n>>18;c.hi[r]=up(n+err,word(1)<<18);
   }
  }
  for(int r=0;r<nr;r++){
   Ray v;std::cin>>v.l>>v.r>>v.rem;for(auto &x:v.a)std::cin>>x;for(auto &x:v.b)std::cin>>x;
   word A=Q,B=Q;wide s1l=0,s1u=0,s2l=0,s2u=0;int last=-1;
   for(const auto& c:cells){
    for(int j=last;j<c.j;j++){A=(wide(A)*v.l)>>52;B=up(wide(B)*v.r,Q);}last=c.j;
    wide a=0,b=wide(v.rem)*c.hi[8],p=0,q=b;
    for(int k=0;k<8;k++){
     a+=wide(v.a[k])*c.lo[k];b+=wide(v.b[k])*c.hi[k];p+=wide(v.a[k])*c.lo[k+1];q+=wide(v.b[k])*c.hi[k+1];
    }
    word u=a>>52,w=up(b,Q),f=p>>52,g=up(q,Q);
    s1l+=(wide(A)*u)>>52;s1u+=up(wide(B)*w,Q);
    wide nn=wide(c.j+1)*u,pp=wide(c.j+1)*w;assert(pp>=f);
    s2l+=(wide(A)*(nn>g?nn-g:0))>>56;s2u+=up(wide(B)*(pp-f),16*Q);
   }
   std::cout<<checked(s1l)<<" "<<checked(s1u)<<" "<<checked(s2l)<<" "<<checked(s2u)<<"\n";
  }
 }
}
