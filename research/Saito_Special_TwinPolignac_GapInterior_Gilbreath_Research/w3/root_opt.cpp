// Exhaust all disjoint adjacent root pairs up to the proven dominance envelope.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
using Wide=__int128_t;
std::string show(Wide n){
    if(n<0)return "-"+show(-n);
    if(n<10)return std::string(1,char('0'+int(n)));
    return show(n/10)+char('0'+int(n%10));
}
bool greater(Wide n,Wide d,Wide a,Wide b){
    assert(d<(Wide(1)<<62) && b<(Wide(1)<<62));
    if(n/d!=a/b)return n/d>a/b;
    return (n%d)*b>(a%b)*d;
}
struct Opt{
    bool set=false;
    Wide num=0,den=1;
    std::vector<int> roots;
    unsigned long long tried=0;
};
using Moments=std::array<Wide,11>;
using Best=std::array<Opt,6>;
int maxdepth=5;
int spacing=2;
void solve(int rank,int depth,int low,Wide den,const Moments& m,std::vector<int>&roots,Best& best){
    int high=std::max(2,rank-1)+spacing*depth;
    for(int a=low;a<=high;a++){
        Moments v{};int next=depth+1;Wide norm=den*a*(a+1);
        for(int k=0;k<=10-2*next;k++)
            v[k]=m[k+2]-(2*a+1)*m[k+1]+a*(a+1)*m[k];
        roots.push_back(a);
        if(next>=2){
            auto& b=best[next];++b.tried;
            if(!b.set || greater(v[0],norm,b.num,b.den)){
                b.set=true;b.num=v[0];b.den=norm;b.roots=roots;
            }
        }
        if(next<maxdepth)solve(rank,next,a+spacing,norm,v,roots,best);
        roots.pop_back();
    }
}
int main(int argc,char**argv){
    if(argc>1)maxdepth=std::stoi(argv[1]);
    if(argc>2)spacing=std::stoi(argv[2]);
    assert(maxdepth>=2 && maxdepth<=5 && spacing>=0 && spacing<=2);
    int X,d,R;
    while(std::cin>>X>>d>>R){
        Moments m{};long long total=0;
        for(int r=0;r<=R;r++){
            long long h;std::cin>>h;total+=h;Wide v=Wide(1-r)*h;
            for(int k=0;k<=10;k++){m[k]+=v;v*=r;}
        }
        assert(R<=105 && total<=1000000000);
        Wide bound=Wide(8)*(R+1)*total;
        for(int k=0;k<10;k++)bound*=std::max(16,R+12);
        assert(bound<(Wide(1)<<125));
        Best best{};std::vector<int> roots;
        solve(R,0,2,1,m,roots,best);
        for(int i=2;i<=maxdepth;i++){
            auto& b=best[i];std::cout<<X<<' '<<d<<' '<<(2*i+1)<<' '<<show(b.num)<<' '<<show(b.den)<<' '<<b.tried;
            for(auto a:b.roots)std::cout<<' '<<a;
            std::cout<<std::endl;
        }
    }
}
