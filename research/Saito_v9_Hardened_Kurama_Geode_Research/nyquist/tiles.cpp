#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using Bin=std::array<U,3>;
constexpr U slots=1<<16,scale=1<<20;
void shell(U n,U z,U base,U next,const std::vector<U>& prices){
    U L=n*n,H=L+n,Umax=H+n,prime_bank_max=n;
    assert(iroot(Umax)<=prime_bank_max && Wide(n)*n>Wide(next)*next*next && z>n);
    std::vector<bool> composite(n+1);std::vector<U> residual(2*n);
    for(U i=0;i<2*n;++i)residual[i]=L+1+i;
    for(U p=2;p<=n;++p)if(!composite[p]){
        for(U v=p*p;v<=n;v+=p)composite[v]=true;
        for(U x=(L/p+1)*p;x<=Umax;x+=p){
            U &v=residual[x-L-1];do{v/=p;}while(v%p==0);
        }
    }
    // Index in order: reciprocal or physical axis, period, head band, half,
    // prime chirality, original j mod 6, complete tile versus boundary.
    static Bin row[2][2][4][3][2][6][2];
    for(auto& a:row)for(auto& b:a)for(auto& c:b)for(auto& d:c)for(auto& e:d)for(auto& f:e)for(auto& g:f)g={};
    U carrier_count=0,first=0,nolate=0;
    for(U i=0;i<2*n;++i){
        U x=L+1+i,v=residual[i];if(v<=z){++nolate;continue;}U j=x/v;
        if(j<2){++first;continue;}++carrier_count;
        auto hit=locate(x,v,base,2*next/base);assert(hit.cof==j&&!hit.rem);
        auto inverse=locate(x,j,base,2*next/base);assert(inverse.cof==v&&!inverse.rem);
        U bot=std::max(z,L/j)+1,top=Umax/j;assert(bot<=v&&v<=top);
        U group=j<=base?0:j<=next?1:j<=2*next?2:3,half=x<H?0:x==H?1:2;
        U power=63-__builtin_clzll(v),slot=U(Wide(v)*slots/(U(1)<<power))-slots;
        U lp=power*scale+prices[slot],up=power*scale+prices[slot+1]+1;
        for(unsigned axis=0;axis<2;++axis)for(unsigned k=0;k<2;++k){
            U mod=k?2*next:base;
            U left=axis?L+1:bot,right=axis?Umax:top,pos=axis?x:v;
            U start=pos/mod*mod;bool full=left<=start&&start+mod-1<=right;
            auto& c=row[axis][k][group][half][v%4==3][j%6][full];
            ++c[0];c[1]+=lp;c[2]+=up;
        }
    }
    assert(carrier_count>0&&first+nolate+carrier_count==2*n);
    std::cout<<"M "<<n<<" "<<base<<" "<<next<<" "<<z<<" "<<carrier_count<<" "<<first<<" "<<nolate<<"\n";
    for(unsigned axis=0;axis<2;++axis)for(unsigned k=0;k<2;++k)
        for(unsigned g=0;g<4;++g)for(unsigned h=0;h<3;++h)for(unsigned c=0;c<2;++c)
          for(unsigned r=0;r<6;++r)for(unsigned f=0;f<2;++f){
            auto b=row[axis][k][g][h][c][r][f];if(b[0])
              std::cout<<axis<<" "<<k<<" "<<g<<" "<<h<<" "<<c<<" "<<r<<" "<<f<<" "<<b[0]<<" "<<b[1]<<" "<<b[2]<<"\n";
          }
}
int main(){
    std::vector<U> t(slots+1);for(auto& v:t)std::cin>>v;
    assert(t.front()==0&&t.back()==scale);U n,z,a,b;while(std::cin>>n>>z>>a>>b)shell(n,z,a,b,t);
}
