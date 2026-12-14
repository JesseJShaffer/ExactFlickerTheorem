// Independent post-open verifier. No shared producer implementation.
// Ordinary segmented reference via complete square-onset least-factor labels.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using U=uint64_t; using A=std::array<U,60>; using B=__uint128_t;
static U rt(U x,int k){U a=0,b=x+1;while(b-a>1){U m=a+(b-a)/2;B t=1;for(int i=0;i<k;i++){t*=m;if(t>x)break;}if(t<=x)a=m;else b=m;}return a;}
static std::vector<U> bank(U n){std::vector<bool> c(n+1,false);std::vector<U> p;for(U i=2;i<=n;i++)if(!c[i]){p.push_back(i);if(i<=n/i)for(U j=i*i;j<=n;j+=i)c[j]=true;}return p;}
static void ar(const A&a){std::cout<<'[';for(U i=0;i<60;i++){if(i)std::cout<<',';std::cout<<a[i];}std::cout<<']';}
static U sum(const A&a){return std::accumulate(a.begin(),a.end(),U(0));}
struct Seg{U L,H;std::vector<uint32_t> f;Seg(U l,U h,const std::vector<U>&p):L(l+(l%2==0)),H(h-(h%2==0)),f((H-L)/2+1,0){for(U q:p){if(q==2)continue;if(q>H/q)break;U start=std::max(q*q,((L+q-1)/q)*q);if(start%2==0)start+=q;for(U x=start;x<=H;x+=2*q){U i=(x-L)/2;if(f[i]==0)f[i]=q;}}}U owner(U x)const{assert(x%2&&x>=L&&x<=H);return f[(x-L)/2];}};
static void wide(U N,U k,U z_override){U L=N*N+1,H=(N+k)*(N+k)-1,z=z_override?z_override:4*rt(N,2)+1;auto p=bank(rt(H,2));Seg s(L,H,p);U cub=rt(H,3);std::vector<U> cut={cub,std::max(cub,N/24),std::max(cub,N/12),std::max(cub,N/6),std::max(cub,N/3),std::max(cub,N/2)};std::sort(cut.begin(),cut.end());cut.erase(std::unique(cut.begin(),cut.end()),cut.end());A R{},pa{},C{};std::vector<A> low(cut.size());U sqi=1,next=(N+1)*(N+1);for(U i=0;i<s.f.size();i++){U x=s.L+2*i;while(sqi<k&&next<x){++sqi;next=(N+sqi)*(N+sqi);}if(sqi<k&&x==next)continue;U o=s.f[i];if(o&&o<=z)continue;U r=x%60;R[r]++;if(!o){pa[r]++;continue;}C[r]++;for(U j=0;j<cut.size();j++)if(o<=cut[j])low[j][r]++;}std::cout<<"{\"N\":"<<N<<",\"k\":"<<k<<",\"z\":"<<z<<",\"R60\":";ar(R);std::cout<<",\"PA60\":";ar(pa);std::cout<<",\"C60\":";ar(C);std::cout<<",\"R\":"<<sum(R)<<",\"PA\":"<<sum(pa)<<",\"C\":"<<sum(C)<<",\"cuts\":[";for(U j=0;j<cut.size();j++){if(j)std::cout<<',';std::cout<<"{\"cut\":"<<cut[j]<<",\"low60\":";ar(low[j]);std::cout<<'}';}std::cout<<"]}\n";}
static void bilateral(U E,U z,U mode){U L=z+1+(z%2),H=E/2-1;H-=H%2==0;assert(L%2&&H%2);U a=mode==1?E-H:L+mode,b=mode==1?E-L:H+mode;auto p=bank(rt(std::max(H,b),2));Seg x(L,H,p),y(a,b,p);U R=0,cm=0,cp=0,D=0,G=0,tileD=0,r=0,l=0,u=0,diag=0;std::vector<U> idx;for(U q:p)if(q>z)idx.push_back(q);U leftN=(std::upper_bound(idx.begin(),idx.end(),rt(H,2))-idx.begin()+15)/16,rightN=(std::upper_bound(idx.begin(),idx.end(),rt(b,2))-idx.begin()+15)/16;std::vector<std::array<U,3>> left(leftN),right(rightN);for(U i=0;i<x.f.size();i++){U t=x.L+2*i,v=mode==1?E-t:t+mode;U q=x.f[i],s=y.owner(v);if((!q||q>z)&&(!s||s>z)){R++;r++;cm+=q!=0;cp+=s!=0;D+=(q&&s);G+=!q&&!s;diag+=q&&q==s;l+=q!=0;u+=s!=0;if(q){U j=(std::lower_bound(idx.begin(),idx.end(),q)-idx.begin())/16;left[j][0]++;}if(s){U j=(std::lower_bound(idx.begin(),idx.end(),s)-idx.begin())/16;right[j][0]++;right[j][1]+=q!=0;right[j][2]+=q==0;}}if(i%64==63||i+1==x.f.size()){if(r>=2&&l+u>r)tileD+=l+u-r;r=l=u=0;}}
 std::cout<<"{\"E\":"<<E<<",\"z\":"<<z<<",\"mode\":"<<mode<<",\"R\":"<<R<<",\"Cminus\":"<<cm<<",\"Cplus\":"<<cp<<",\"overlap\":"<<D<<",\"floor\":"<<G<<",\"tile_overlap_lb\":"<<tileD<<",\"diagonal\":"<<diag<<",\"blocks\":[";bool first=true;for(int side=0;side<2;side++){auto &v=side?right:left;for(auto t:v){if(!first)std::cout<<',';first=false;std::cout<<'['<<t[0]<<','<<t[1]<<','<<t[2]<<']';}}std::cout<<"]}\n";}
int main(int argc,char**argv){assert(argc==5);std::string mode=argv[1];U a=std::stoull(argv[2]),b=std::stoull(argv[3]),c=std::stoull(argv[4]);if(mode=="wide")wide(a,b,c);else if(mode=="bilateral")bilateral(a,b,c);else return 2;}
