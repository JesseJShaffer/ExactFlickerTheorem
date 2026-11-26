#include <bits/stdc++.h>
using namespace std;
static inline int rootfloor(int e) {int n=(int)sqrt((double)e); while((long long)(n+1)*(n+1)<=e)++n;while((long long)n*n>e)--n;return n;}
int main(int argc,char**argv){
 if(argc!=3){cerr<<"usage: emax outfile.csv\n";return 2;}
 int maxE=atoi(argv[1]);vector<uint8_t> isp(maxE+1,1);isp[0]=isp[1]=0;
 for(int p=2;p*p<=maxE;++p)if(isp[p])for(int k=p*p;k<=maxE;k+=p)isp[k]=0;
 vector<int> pos;for(int p=7;p<maxE/2;++p)if(isp[p]&&p%6==1)pos.push_back(p);
 ofstream o(argv[2]);
 o<<"E,family,M,sqrt_floor,r_star,r_ext,delta_rstar_to_ext,ext_first_p_all,ext_first_p_high,ext_hit_boundary3,dist_ext_all,dist_ext_high,near_sqrt_p,dist_sqrt_abs,dist_sqrt_rel,near_sqrt_side,below_sqrt_first_p,above_sqrt_first_p,n_candidates_outer,n_hits_outer,n_candidates_inner,n_hits_inner,outer_nonempty,inner_nonempty,W_quarter,n_candidates_extW,n_hits_extW,n_candidates_sqrtW,n_hits_sqrtW,extW_nonempty,sqrtW_nonempty,near_sqrt_within_W_2,nearest_side_same_as_ext\n";
 int n=0;for(int E=98;E<=maxE;E+=6){int cls=E%12;if(cls!=2&&cls!=8)continue;int M=E/2,S=rootfloor(E);double root=sqrt((double)E);
  int full_ext=isp[E-3]?3:-1,hi_ext=-1;
  auto l=lower_bound(pos.begin(),pos.end(),M); // first prime >= midpoint
  auto hit=[&](int p){return p>=7&&p<M&&isp[E-p];};
  // Extremis first pair by searching actual ascending prime rail.
  for(auto j=pos.begin();j!=l;++j){if(hit(*j)){hi_ext=*j;break;}}
  if(full_ext<0)full_ext=hi_ext;
  if(hi_ext<0){cerr<<"missing high pair "<<E<<"\n";return 3;}
  // Nearest physical prime pair to sqrt E, permitting both sides, tie breaks toward smaller p.
  auto it=lower_bound(pos.begin(),l,S); int up=(int)(it-pos.begin()), dn=up-1;
  int best=-1,firstBelow=-1,firstAbove=-1;double bestD=1e9;
  while(dn>=0||up<(int)(l-pos.begin())){
    double du=up<(int)(l-pos.begin())?fabs((double)pos[up]-root):1e20;
    double dd=dn>=0?fabs((double)pos[dn]-root):1e20;
    bool chooseDn=(dd<=du);int pp=chooseDn?pos[dn--]:pos[up++];
    if(hit(pp)){best=pp;bestD=fabs(pp-root);break;}
  }
  // Get closest prime-pair on each side of sqrt, from outward-inward search on the p-axis.
  auto sit=lower_bound(pos.begin(),l,S);for(auto z=sit;z!=pos.begin();){--z;if(hit(*z)){firstBelow=*z;break;}}
  for(auto z=sit;z!=l;++z)if(hit(*z)){firstAbove=*z;break;}
  // adjacent sqrt-width windows in physical p: [7,S) vs [S,2S-7), equal length S-7
  int outN=0,outHit=0,inN=0,inHit=0;
  auto outer_end=lower_bound(pos.begin(),l,S);
  for(auto z=pos.begin();z!=outer_end;++z){++outN;if(hit(*z))++outHit;}
  for(auto z=outer_end;z!=l&&*z<2*S-7;++z){++inN;if(hit(*z))++inHit;}
  // Equal quarter-sqrt windows: [7,7+W) vs [S-floor(W/2),S+ceil(W/2))
  int W=max(1,S/4),a=7,b=7+W,c=S-W/2,d=c+W;
  int extN=0,extHit=0,sN=0,sHit=0;
  for(auto z=pos.begin();z!=l&&*z<b;++z)if(*z>=a){++extN;if(hit(*z))++extHit;}
  auto u=lower_bound(pos.begin(),l,c);for(auto z=u;z!=l&&*z<d;++z){++sN;if(hit(*z))++sHit;}
  bool windows_disjoint = b<=c;
  if(E>=1000&&!windows_disjoint){cerr<<"window overlaps at "<<E<<"; W="<<W<<"\n";return 4;}
  o<<E<<",E"<<(cls==2?"02":"08")<<","<<M<<","<<S<<","<<setprecision(10)<<fixed<<M-root<<","<<M-3<<","<<root-3<<","<<full_ext<<","<<hi_ext<<","<<(int)isp[E-3]<<","<<full_ext-3<<","<<hi_ext-7<<","<<best<<","<<bestD<<","<<bestD/root<<","<<(best<root?"outer":"inner")<<","<<firstBelow<<","<<firstAbove<<","<<outN<<","<<outHit<<","<<inN<<","<<inHit<<","<<(outHit>0)<<","<<(inHit>0)<<","<<W<<","<<extN<<","<<extHit<<","<<sN<<","<<sHit<<","<<(extHit>0)<<","<<(sHit>0)<<","<<(bestD<=W/2.0)<<","<<(best<=S)<<"\n";
  if(++n%40000==0)cerr<<"processed "<<n<<"\n";
 }
 cerr<<"rows "<<n<<"\n";return 0;
}
