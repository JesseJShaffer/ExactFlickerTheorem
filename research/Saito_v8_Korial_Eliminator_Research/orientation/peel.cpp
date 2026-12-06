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
struct Point{I n,recip;int sign,chiral;bool gate;};
struct Pfx{I count=0,wt=0;void inc(Point p,int e){count+=e;wt+=e*p.recip;}};
struct Cell{I count=0;Z lo=0,hi=0;void add(Point a,Pfx b){count+=b.count;lo+=Z(a.recip)*b.wt;hi+=Z(a.recip+1)*(b.wt+b.count);}};
int main(){
 for(I D: {163,427,1007,1483,2683,4027,5923}){
    I Y=D*D,A=30*D,H=2*Y;std::vector<unsigned char> live(H+1,1);
    I max_target=H,prime_bank_max=live.size()-1;assert(root(max_target)<=prime_bank_max);
    for(I p=2;p<=root(H);p++)if(live[p])for(I j=p*p;j<=H;j+=p)live[j]=0;
    auto chi=character(D,live);std::vector<Point> pts;I small=7,large=0;
    while(!(live[small]&&chi[small%D]>0))small++;
    for(I n=Y+1;n<=H;n++)if(live[n]){int sign=chi[n%D];assert(sign);
        if(sign>0&&large==0)large=n;
        pts.push_back({n,T/n,sign,n%4==3,chi[(n*n-1)%D]>=0});}
    assert(large>Y&&small<D);
    assert(Z(pts.size())*pts.size()*(1+T/Y)*(1+T/Y)<(Z(1)<<120));
    for(I s:{small,large}){
      I ext=A*s;assert(A%s);bool tiny=s==small;
      // Five signed product-wave bands plus a thin nonzero original-slot cut.
      I Y2=Y*Y,center=2*Y2/ext*ext;
      std::vector<I> cuts={Y2,(3*Y2/2/ext)*ext,center,center+ext/2,center+ext,(3*Y2/ext)*ext,4*Y2};
      // If the anchor is large, a rounded cut may fall outside the triangle.
      for(auto &k:cuts)k=std::min(4*Y2,std::max(Y2,k));
      std::sort(cuts.begin(),cuts.end());cuts.erase(std::unique(cuts.begin(),cuts.end()),cuts.end());
      int slots=tiny?s:2; // exact residues for small s; zero/nonzero for large s
      auto key=[&](Point b){return 4*int(tiny?b.n%s:(b.n%s!=0))+2*(b.sign<0)+b.chiral;};
      std::vector<Pfx> all(4*slots);
      for(auto p:pts)all[key(p)].inc(p,1);
      std::cout<<"D "<<D<<" "<<A<<" "<<s<<" "<<ext<<" "<<prime_bank_max<<" "<<pts.size()<<"\n";
      std::vector<Cell> prev(slots*16);
      for(I C:cuts){
        std::vector<Pfx> right=all,left(4*slots);size_t end=pts.size();
        std::vector<Cell> now(slots*16);
        for(size_t i=0;i<pts.size();i++){
          Point a=pts[i];I B=C/a.n;
          // A*T+s_shear/r native address; clip the quotient with its exact remainder.
          I tw=C/A,Tsuper=tw/s,sh=tw%s,rs=C%A,rem=C%a.n;
          assert(Z(Tsuper)*ext+sh*A+rs==Z(a.n)*B+rem);
          while(end&&pts[end-1].n>B){--end;right[key(pts[end])].inc(pts[end],-1);}
          left[key(a)].inc(a,1);if(end<=i+1)break;if(!a.gate)continue;
          for(int k=0;k<slots*4;k++){
            Pfx b{right[k].count-left[k].count,right[k].wt-left[k].wt};
            if(!b.count)continue;
            int ra=k/4;
            int r=tiny?(a.n%s)*ra%s:((a.n%s)!=0&&ra!=0);
            int quad=(a.sign>0)?(k%4<2?0:3):(k%4<2?1:2);
            now[16*r+4*quad+2*a.chiral+k%2].add(a,b);
          }
        }
        std::cout<<"C "<<C;
        for(size_t j=0;j<now.size();j++){auto u=now[j],v=prev[j];assert(u.count>=v.count);
          std::cout<<" "<<u.count-v.count<<" "<<str(u.lo-v.lo)<<" "<<str(u.hi-v.hi);}
        std::cout<<"\n";prev=now;
      }
      // Witnessed oriented lift on every nonempty Q cell with both chiral parities.
      std::array<int,4> last;last.fill(-1);bool seen[16]={};
      for(int i=int(pts.size())-1;i>=0;i--){auto a=pts[i];
        if(a.gate)for(int k=0;k<4;k++)if(last[k]>=0){auto b=pts[last[k]];
          int tag=(a.sign<0)*8+a.chiral*4+k;if(seen[tag])continue;seen[tag]=true;
          I x=a.n*b.n,tw=x/A;
          std::cout<<"S "<<tag<<" "<<a.n<<" "<<b.n<<" "<<tw/s<<" "<<tw%s<<" "<<x%A<<" "<<x/a.n<<" "<<x%a.n<<"\n";}
        last[(a.sign<0)*2+a.chiral]=i;}
    }
 }
}
