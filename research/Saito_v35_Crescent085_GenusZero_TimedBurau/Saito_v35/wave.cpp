#include "quotient_core.hpp"
#include <set>
#include <numeric>
I ap_count(I l,I h,I q,I r){if(l>h)return 0;return (h+q-r)/q-(l-1+q-r)/q;}
I invmod(I a,I p){I v=1,e=p-2;a%=p;while(e){if(e&1)v=v*a%p;a=a*a%p;e/=2;}return v;}
struct Group{I phase;int count;I mina;};
struct Source{int q,qi;vector<vector<Group>>g;int stage;};
struct BRes{I lo,hi,cap,rank,energy,budget,energy_live,card_live;U qvis,phvis;vector<I>stagecap,diameters,stageblockcounts;};
struct Wave{
 int A,delta,limit,hk;Engine e;vector<int>S;vector<pair<int,int>> blocks;vector<Source>sources;vector<int>stages;I E0=0;U period_checks=0,forecast_calls=0,phase_vis=0,q_vis=0;int K;
 Wave(int a,int d,int end):A(a),delta(d),limit(end),e(isq(I(end+1)*a+d-1)){
 hk=0;for(int p:e.P){if(p>A||A%p)break;hk++;} // supplied widths have contiguous prime head; verify below
 for(int p:e.P)if(p<=A)assert((A%p==0)==(p<=e.P[hk-1]));
 for(int i=0;i<A;i++){bool ok=true;for(int k=0;k<hk;k++)if((i+d)%e.P[k]==0){ok=false;break;}if(ok)S.push_back(i);}
 // Non-singleton offset cells, dyadic partition in physical coordinate. Keep head offsets intact.
 K=1;while(2*K<=A/16 && K<32)K*=2;for(int b=0;b<K;b++)blocks.push_back({b*A/K,(b+1)*A/K});
 // Whole-frame block 0, followed by offset subblocks.
 int prev=0;for(int x:S){I g=x-prev;E0+=g*(g-1);prev=x;}I g=A-prev;E0+=g*(g-1);
 for(int k=hk;k<(int)e.P.size();k++){int q=e.P[k]; Source s{q,k,vector<vector<Group>>(K+1),0};s.stage=(int)(q>isq(A))+(int)(q>A/4)+(int)(q>A/2);I iq=invmod(A,q);vector<map<int,pair<int,int>>>g(K+1);for(int x:S){int r=((q-(x+delta)%q)*iq)%q;int b=min(K-1,(int)((I(x+1)*K-1)/A))+1;for(int z:{0,b}){auto &v=g[z][r];if(v.first==0)v.second=x;v.first++;v.second=min(v.second,x);}}
 for(int z=0;z<=K;z++){I sum=0;for(auto [r,v]:g[z]){sum+=v.first;s.g[z].push_back({r,v.first,v.second});}int supply= z==0?S.size():lower_bound(S.begin(),S.end(),blocks[z-1].second)-lower_bound(S.begin(),S.end(),blocks[z-1].first);assert(sum==supply);period_checks++;sort(s.g[z].begin(),s.g[z].end(),[](auto&a,auto&b){return a.count>b.count||(a.count==b.count&&a.phase<b.phase);});}sources.push_back(move(s));}
 }
 // Source capacity: whole non-singleton frame-band cofactor interval + phase maximum.
 // No evaluation of a single frame or individual q,a ray; the phase table is raw periodic geometry.
 I source_cap(const Source&s,I j0,I j1,int z,I U){I a=z?blocks[z-1].first:0,b=z?blocks[z-1].second:A;
 I lo=max<I>(s.q,cd(j0*A+delta+a,s.q)),hi=(j1*A+delta+b-1)/s.q;if(lo>hi)return 0;int cut=max(hk,min(s.qi,e.kcut(isq(hi))));I count=e.rough(lo,hi,cut);if(!count)return 0;for(auto g:s.g[z]){phase_vis++; // onset lower bound using largest possible offset, deliberately conservative
 I jl=max<I>(j0,cd(I(s.q)*s.q-delta-b+1,A));if(jl<j0)jl=j0;
 if(ap_count(jl,j1,s.q,g.phase)>0)return min<I>(count,g.count);}return 0;}
 BRes band(I j0,I j1){assert(j1>j0);forecast_calls++;I U=(j1+1)*A+delta-1;vector<vector<I>>stage(4,vector<I>(K+1));uint64_t v0=q_vis,f0=phase_vis;
 for(auto&s:sources){if(I(s.q)*s.q>U)break;q_vis++;I c=source_cap(s,j0,j1,0,U);if(!c)continue;stage[s.stage][0]+=c;for(int z=1;z<=K;z++)stage[s.stage][z]+=min(c,source_cap(s,j0,j1,z,U));}
 vector<I>sc,D,nb;vector<I>cum(K+1);I budget=E0,prevD=0;int prev=0;for(int x:S){prevD=max<I>(prevD,x-prev);prev=x;}prevD=max<I>(prevD,A-prev);
 for(auto&cs:stage){for(int z=0;z<=K;z++)cum[z]+=cs[z];vector<pair<int,int>>live;for(int b=0;b<K;b++){auto[a,c]=blocks[b];I supply=lower_bound(S.begin(),S.end(),c)-lower_bound(S.begin(),S.end(),a);if(supply>cum[b+1])live.push_back({a,c});}
 I diam=A;if(!live.empty()){diam=max<I>(live.front().second,A-live.back().first);for(int b=1;b<(int)live.size();b++)diam=max<I>(diam,live[b].second-live[b-1].first);}
 // If final certified occupancy is not available, prior gap + kill-count coalescence is still a sound cap.
 diam=min({I(A),diam,(cs[0]+1)*prevD});prevD=diam;sc.push_back(cs[0]);D.push_back(diam);nb.push_back(live.size());budget+=cs[0]*2*(diam/2)*(diam-diam/2);
 }
 I rank=max<I>(0,(I)S.size()-cum[0]);I block_rank=0;for(int b=0;b<K;b++){auto[a,c]=blocks[b];I supply=lower_bound(S.begin(),S.end(),c)-lower_bound(S.begin(),S.end(),a);block_rank+=max<I>(0,supply-cum[b+1]);}rank=max(rank,block_rank);
 // Energy receiver is separate from cardinal occupancy; do not condition the forecast on actual witness labels.
 bool elive=budget<I(A)*(A-1);return {j0,j1,(I)S.size()-rank,rank,E0,budget,elive,rank>0,q_vis-v0,phase_vis-f0,sc,D,nb};}
};
int main(int argc,char**argv){int A=stoi(argv[1]),delta=stoi(argv[2]),limit=4*A;Wave w(A,delta,limit);vector<BRes>accepted;I j=1;int failwidth=0;I energy_only=0,card_only=0,both=0;while(j<=limit){int width=64;while(width>limit-j+1)width/=2;bool ok=false;while(width>=2){auto b=w.band(j,j+width-1);if(b.energy_live||b.card_live){accepted.push_back(b);j+=width;ok=true;energy_only+=b.energy_live&&!b.card_live;card_only+=!b.energy_live&&b.card_live;both+=b.energy_live&&b.card_live;break;}width/=2;}if(!ok){failwidth=width;break;}}
 cout<<"{\"A\":"<<A<<",\"delta\":"<<delta<<",\"L\":"<<j<<",\"search_end\":"<<limit<<",\"slots\":"<<w.S.size()<<",\"offset_blocks\":"<<w.K<<",\"source_period_conservation_checks\":"<<w.period_checks<<",\"non_singleton_bands\":"<<accepted.size()<<",\"band_attempts\":"<<w.forecast_calls<<",\"source_visits\":"<<w.q_vis<<",\"phase_group_visits\":"<<w.phase_vis<<",\"quotient_calls\":"<<w.e.roughcalls<<",\"internal_quotient_visits\":"<<w.e.quotientvisits<<",\"energy_only_bands\":"<<energy_only<<",\"cardinality_only_bands\":"<<card_only<<",\"both_bands\":"<<both<<",\"bands\":[";for(int k=0;k<(int)accepted.size();k++){auto b=accepted[k];cout<<(k?",":"")<<"{\"lo\":"<<b.lo<<",\"hi\":"<<b.hi<<",\"rank\":"<<b.rank<<",\"initial_energy\":"<<b.energy<<",\"energy_budget\":"<<b.budget<<",\"energy_live\":"<<b.energy_live<<",\"card_live\":"<<b.card_live<<",\"stage_caps\":[";for(int z=0;z<4;z++)cout<<(z?",":"")<<b.stagecap[z];cout<<"],\"diameters\":[";for(int z=0;z<4;z++)cout<<(z?",":"")<<b.diameters[z];cout<<"],\"certified_blocks\":[";for(int z=0;z<4;z++)cout<<(z?",":"")<<b.stageblockcounts[z];cout<<"]}";}cout<<"]"<<flush;
 // Independent complete square-onset prime screen after forecast lock; no forecast destination bitmap.
 I U=j*A+delta-1;vector<char>comp(U+1);if(U>=0)comp[0]=1;if(U>=1)comp[1]=1;for(int q:w.e.P){if(I(q)*q>U)break;for(I x=I(q)*q;x<=U;x+=q)comp[x]=1;}
 I frames=0,minrank=A;for(auto b:accepted)for(I f=b.lo;f<=b.hi;f++){I cnt=0;for(int x:w.S)cnt+=!comp[f*A+delta+x];assert(cnt>=max<I>(b.rank,b.energy_live));minrank=min(minrank,cnt);frames++;}cout<<",\"independent_frames\":"<<frames<<",\"min_actual_live\":"<<(frames?minrank:0)<<",\"strict_L_gt_A\":"<<(j>A?"true":"false")<<",\"handoff_to_2A\":"<<(I(A)*(j-1)+delta>=I(2*A-1)*(2*A-1)+1?"true":"false")<<"}\n";
}
