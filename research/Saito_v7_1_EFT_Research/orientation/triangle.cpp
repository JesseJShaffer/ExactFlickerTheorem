// Finite lower-owner triangle. Increasing product cuts are physical wave addresses.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using I = std::int64_t;
using Z = __int128_t;
constexpr I T = I(1)<<44;
I root(I n) { I a=0,b=n+1; while(b-a>1){I m=(a+b)/2; if(m<=n/m)a=m;else b=m;} return a;}
std::vector<int> character(I D,const std::vector<unsigned char>& live){
    std::vector<int> table(D,1);I conductor=1;
    for(I p=3;p<=D;p+=2) if(D%p==0&&live[p]){
        assert(D%(p*p)!=0);conductor*=p;
        std::vector<int> local(p,-1);local[0]=0;
        I sq=1,step=3;
        for(I x=1;x<=p/2;++x){local[sq]=1;sq=(sq+step)%p;step+=2;}
        for(I n=0;n<D;++n)table[n]*=local[n%p];
    }
    assert(conductor==D);return table;
}
std::string str(Z x){if(!x)return "0";std::string s;while(x){s.push_back(char('0'+x%10));x/=10;}std::reverse(s.begin(),s.end());return s;}
struct Point {int p,kind; bool gate; I reciprocal;};
struct Mass {I n=0;Z lo=0,hi=0;};
struct Prefix {I n=0,weight=0;void move(const Point& p,int delta){n+=delta;weight+=delta*p.reciprocal;}};
int main(){
 for(I D: {163,427,1007,1483,2683,4027,5923}){
    I Y=D*D,A=30*D,top=2*Y;
    assert(D%2&&D%3&&D%5); // Physical common multiple is minimal by disjoint factors.
    std::vector<unsigned char> live(top+1,1);
    I bank_max=top; assert(root(top)<=bank_max);
    for(I p=2;p<=root(top);++p)if(live[p])for(I j=p*p;j<=top;j+=p)live[j]=0;
    auto symbol=character(D,live);
    std::vector<Point> points; std::array<Prefix,8> all{};
    for(I p=Y+1;p<=top;++p)if(live[p]){
      int chi=symbol[p%D];assert(chi);int kind=4*(chi<0)+2*(p%4==3)+int((p/A)%2);
      Point pt{int(p),kind,symbol[(p*p-1)%D]>=0,T/p};
      points.push_back(pt);all[kind].move(pt,1);}
    assert(Z(points.size())*(T/(Y+1)+1)<(Z(1)<<62));
    assert(Z(points.size())*points.size()*(T/(Y+1)+1)*(T/(Y+1)+1)<(Z(1)<<120));
    I y2=Y*Y;
    // Include both ends of the same physical product wave centered near 2D^4.
    I w=(2*y2/A)*A;
    std::vector<I> cuts={y2,(3*y2/2/A)*A+A/3,w,w+A/2,w+A,(5*y2/2/A)*A+2*A/3,(3*y2/A)*A,(7*y2/2/A)*A,4*y2};
    std::array<Mass,64> prev{};
    std::cout<<"D "<<D<<" "<<A<<" "<<points.size()<<" "<<bank_max<<"\n";
    for(I cut:cuts){
      auto right=all;std::array<Prefix,8> left{};std::array<Mass,64> result{};size_t end=points.size();
      for(size_t i=0;i<points.size();++i){
        auto a=points[i];while(end&&points[end-1].p>cut/a.p){--end;right[points[end].kind].move(points[end],-1);}
        left[a.kind].move(a,1);
        if(end<=i+1)break;
        if(!a.gate)continue;
        for(int k=0;k<8;++k){
          I n=right[k].n-left[k].n,weight=right[k].weight-left[k].weight;
          Mass& m=result[8*a.kind+k];
          m.n+=n;m.lo+=Z(a.reciprocal)*weight;m.hi+=Z(a.reciprocal+1)*(weight+n);
        }
      }
      std::cout<<"C "<<cut;
      for(size_t j=0;j<64;++j){auto m=result[j];auto l=prev[j];assert(m.n>=l.n);std::cout<<" "<<m.n-l.n<<" "<<str(m.lo-l.lo)<<" "<<str(m.hi-l.hi);}
      std::cout<<"\n";prev=result;
    }
    // A first witness per nonempty quadrant/chiral/wave parity bucket.
    std::array<bool,64> seen{};std::array<int,8> next{};next.fill(-1);
    for(int i=int(points.size())-1;i>=0;--i){auto a=points[i];if(a.gate)for(int k=0;k<8;++k)if(next[k]>=0&&!seen[8*a.kind+k]){
        auto b=points[next[k]];I x=I(a.p)*b.p,t=x/A,r=x%A;
        assert((t*(A%a.p)+r)%a.p==0 && x/a.p==b.p && t*A+r==x);
        assert(-x==(-t-(r>0))*A+(r>0?A-r:0));
        std::cout<<"S "<<8*a.kind+k<<" "<<a.p<<" "<<b.p<<" "<<t<<" "<<r<<" "<<x/a.p<<" "<<x%a.p<<"\n";
        seen[8*a.kind+k]=true;}next[a.kind]=i;}
 }
}
