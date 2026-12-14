// PG6. Exact population-only rough/semiprime/triprime set decomposition.
// Source labels only: complete bank through floor(sqrt(max endpoint)).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>
using U=uint64_t;using W=__uint128_t;
enum K{BANK_EXT,BANK_MARK,BANK_VISIT,BANK_RANK,TABLE,PHI,PHITAB,PHITERM,PI,PICACHE,PINEW,PISOURCE,S2GROUP,S2IND,S3OUT,S3GROUP,S3IND,DELTA,DELTAZERO,DELTAONE,DELTATAB,DELTATERM,CLIP2,CLIP3,CLIPZERO,CLIPONE,COARSE_OWNER,COARSE_PAIR,COARSE_EDGES,COARSE_BINS,COARSE_FLOW,COARSE_PHASE_REJECT,COARSE_RANK_QUERY,COARSE_RANK_SELECT,COARSE_RANK_STEPS,COARSE_SINGLETON_PROJECTIONS,COARSE_MIN_BIN_SUPPORT,COARSE_COFACTOR_REJECT,COARSE_COFACTOR_TEST,COARSE_RELAXED,COARSE_RANK_HIT,NUM};
const char* names[]={"bank_square_extensions","bank_mark_attempts","bank_candidate_visits","bank_rank_entries","source_phi_table_entries","phi_prefix_calls","phi_table_reads","phi_terminal_rank","prime_rank_calls","prime_rank_cache_hits","prime_rank_recursive_states","source_rank_reads","semiprime_quotient_groups","semiprime_source_indices_represented","triprime_outer_sources","triprime_quotient_groups","triprime_middle_indices_represented","rough_delta_calls","equal_endpoint_cancellations","rough_delta_singleton_support","delta_table_reads","delta_terminal_rank","clipped_semiprime_groups","clipped_triprime_middle_groups","empty_quotient_groups","singleton_cofactor_interval_groups","coarse_owner_visits","coarse_middle_prime_visits","coarse_edges","coarse_bins","coarse_flow_edge_visits","coarse_phase_rejections","coarse_rough_rank_queries","coarse_rank_select_calls","coarse_rank_select_steps","coarse_singleton_projection_counts","coarse_min_bin_support","whole_cofactor_phase_rejections","whole_cofactor_phase_tests","relaxed_empty_phase_projections","coarse_rank_cache_hits"};
using Ops=std::array<U,NUM>;static Ops w{};
static U root(U x,int e){U l=0,h=1;auto ok=[&](U v){W a=1;for(int i=0;i<e;i++){a*=v;if(a>x)return false;}return true;};while(ok(h))h*=2;while(h-l>1){U m=l+(h-l)/2;if(ok(m))l=m;else h=m;}return l;}
struct Sp{U sq=0,mix=0,cube=0,rep_l=0,rep_g=0,distinct=0;U total()const{return sq+mix+cube+rep_l+rep_g+distinct;}};
static std::vector<int>P;static std::vector<uint32_t> pi0;static std::vector<std::vector<uint32_t>> tab;static U bank_limit;static int tab_a,tab_x;static std::unordered_map<U,U> pcache;
static U pi_count(U x);
static void make_bank(U B){bank_limit=B;std::vector<uint8_t> c(B+1,0);c[0]=c[1]=1;U M=2;P.push_back(2);
 while(M<B){U T=std::min<U>(B,(M+1)*(M+1)-1);w[BANK_EXT]++;for(U p:P){if(p*p>T)break;U start=std::max(p*p,((M+p)/p)*p);if(start<=T){w[BANK_MARK]+=(T-start)/p+1;for(U n=start;n<=T;n+=p)c[n]=1;}}for(U n=M+1;n<=T;n++){w[BANK_VISIT]++;if(!c[n])P.push_back(n);}M=T;}
 pi0.resize(B+1);for(U i=1;i<=B;i++){pi0[i]=pi0[i-1]+!c[i];w[BANK_RANK]++;}tab_a=std::min<int>(80,P.size());tab_x=std::min<U>(65536,B+1);tab.assign(tab_a+1,std::vector<uint32_t>(tab_x));for(int x=0;x<tab_x;x++)tab[0][x]=x;for(int a=1;a<=tab_a;a++)for(int x=0;x<tab_x;x++){tab[a][x]=tab[a-1][x]-tab[a-1][x/P[a-1]];w[TABLE]++;}}
static U phi(U x,int a){w[PHI]++;if(!x||!a)return x;if(x<=(U)P[a-1])return 1;if(a<=tab_a&&x<(U)tab_x){w[PHITAB]++;return tab[a][x];}if(a==6&&tab_x>30030){w[PHITAB]++;return (x/30030)*tab[6][30030]+tab[6][x%30030];}if(x<=bank_limit&&(U)P[a-1]*P[a-1]>x){w[PHITERM]++;return pi0[x]-a+1;}return phi(x,a-1)-phi(x/P[a-1],a-1);}
static U isum(U i,U j){return (W)(j-i)*(i+j-1)/2;}
// Prefix masses, ordered prime factors with multiplicity; no destination product emitted.
static Sp species_prefix(U x,int a){Sp s;if(!x)return s;U b=pi_count(root(x,2)),c=pi_count(root(x,3));if(b<=(U)a)return s;s.sq=b-a;U two=0;
 for(U i=a;i<b;){U t=x/P[i],j=std::min<U>(b,std::upper_bound(P.begin()+i,P.begin()+b,x/t)-P.begin());assert(j>i);U k=pi_count(t);assert(k>=j);two+=(j-i)*k-isum(i,j);w[S2GROUP]++;w[S2IND]+=j-i;i=j;}assert(two>=s.sq);s.mix=two-s.sq;
 if(c<=(U)a)return s;
 s.cube=c-a;U three=0;
 for(U i=a;i<c;i++){U t=x/P[i],d=pi_count(root(t,2));assert(d>i);w[S3OUT]++;U k=pi_count(t/P[i]);assert(k>i);s.rep_l+=k-i-1;s.rep_g+=d-i-1;
 for(U j=i;j<d;){U q=t/P[j],z=std::min<U>(d,std::upper_bound(P.begin()+j,P.begin()+d,t/q)-P.begin());assert(z>j);k=pi_count(q);assert(k>=z);three+=(z-j)*k-isum(j,z);w[S3GROUP]++;w[S3IND]+=z-j;j=z;}}assert(three>=s.cube+s.rep_l+s.rep_g);s.distinct=three-s.cube-s.rep_l-s.rep_g;return s;}
static U pi_count(U x){w[PI]++;if(x<=bank_limit){w[PISOURCE]++;return pi0[x];}auto it=pcache.find(x);if(it!=pcache.end()){w[PICACHE]++;return it->second;}w[PINEW]++;int a=pi0[root(x,4)];U r=phi(x,a);Sp s=species_prefix(x,a);assert(r>=1+s.total());U ans=r-1-s.total()+a;pcache.emplace(x,ans);return ans;}
// Coupled MUR prefix differences. Support-one cofactor counts metered.
static U delta(U v,U u,int a){w[DELTA]++;assert(u>=v);if(u==v){w[DELTAZERO]++;return 0;}if(u-v==1)w[DELTAONE]++;if(!a)return u-v;if(u<=(U)P[a-1])return v==0?1:0;if(a<=tab_a&&u<(U)tab_x){w[DELTATAB]++;return tab[a][u]-tab[a][v];}if(a==6&&tab_x>30030)return phi(u,a)-phi(v,a);if(u<=bank_limit&&(U)P[a-1]*P[a-1]>u){w[DELTATERM]++;return pi0[u]-pi0[std::max<U>(v,P[a-1])]+(v==0);}U p=P[a-1],aa=delta(v,u,a-1),bb=delta(v/p,u/p,a-1);assert(aa>=bb);return aa-bb;}
// Coarse cofactor-bin upper capacity. Each factor exceeds half the span, hence
// any fixed prime is used by at most one distinct composite in the window.
// No prime membership test at a particular cofactor value: all GPF supply
// queries use whole bins of >=8 integers. Source phases use a virtual wheel.
struct Edge{int to,rev;U cap;};

// Variable physical-width bins, each of k exact rough cofactor ordinal slots.
// Membership is projected to a bin by rank bounds. No individual g prime test.
static U coarse_cap(U v,U u,int a,int k,int phase_z,bool ordinal,bool relax=false){assert((ordinal?k>=4:k>=8)&&a<(int)P.size()&&2ULL*P[a]>u-v-1&&phase_z<=P[a-1]);U b=pi_count(root(u,2)),c=pi_count(root(u,3));std::map<U,std::set<U>> incidence;std::set<U> bins;int az=pi0[phase_z];
 std::unordered_map<U,U> rank_cache;std::map<U,std::pair<U,U>> refs;
 auto rr=[&](U x){w[COARSE_RANK_QUERY]++;auto it=rank_cache.find(x);if(it!=rank_cache.end()){w[COARSE_RANK_HIT]++;return it->second;}U n=phi(x,az);rank_cache[x]=n;return n;};
 auto select=[&](U idx,U ref,U f){w[COARSE_RANK_SELECT]++;auto at=[&](U x){return x>=ref?f+delta(ref,x,az):f-delta(x,ref,az);};U l,h,step=1;if(idx>f){l=ref;h=ref+step;while(at(h)<idx){step*=2;h=ref+step;w[COARSE_RANK_STEPS]++;}}else{h=ref;l=ref>step?ref-step:0;while(at(l)>=idx){step*=2;l=ref>step?ref-step:0;w[COARSE_RANK_STEPS]++;}}while(h-l>1){U m=l+(h-l)/2;w[COARSE_RANK_STEPS]++;if(at(m)>=idx)h=m;else l=m;}return h;};
 auto project=[&](U i,U den,U gfloor){U lo=std::max(gfloor,v/den+1),hi=u/den;if(lo>hi)return;U n=delta(lo-1,hi,az);if(!n){w[COARSE_PHASE_REJECT]++;return;}U f=rr(lo-1),t=f+n;if(t==f){if(relax&&lo+(lo%2==0)<=hi){incidence[i].insert(f/k);bins.insert(f/k);w[COARSE_RELAXED]++;}else w[COARSE_PHASE_REJECT]++;return;}w[COARSE_SINGLETON_PROJECTIONS]+=t-f==1;
 if(ordinal){for(U id=f/k;id<=(t-1)/k;id++){incidence[i].insert(id);bins.insert(id);refs.emplace(id,std::make_pair(lo-1,f));}}else{
 for(U id=lo/k;id<=hi/k;id++){U L=std::max(lo,id*k),H=std::min(hi,(id+1)*k-1);if(rr(H)==rr(L-1))continue;incidence[i].insert(id);bins.insert(id);}}};
 for(U i=a;i<b;i++){w[COARSE_OWNER]++;U V=v/P[i],H=u/P[i];if(V==H)continue;w[COARSE_COFACTOR_TEST]++;if(!relax&&delta(V,H,az)==0){w[COARSE_COFACTOR_REJECT]++;continue;}project(i,P[i],P[i]);if(i<c){U d=pi_count(root(H,2));for(U j=i;j<d;j++){w[COARSE_PAIR]++;project(i,(U)P[i]*P[j],P[j]);}}}
 int sink=1+incidence.size()+bins.size(),n=sink+1;std::vector<std::vector<Edge>> G(n);auto add=[&](int x,int y,U cap){G[x].push_back({y,(int)G[y].size(),cap});G[y].push_back({x,(int)G[x].size()-1,0});};std::map<U,int> ids;std::map<U,U> supplies;int ix=1+incidence.size();U min_support=UINT64_MAX;for(U id:bins){ids[id]=ix++;U L,H;if(ordinal){auto [ref,fr]=refs.at(id);L=select(id*k+1,ref,fr);H=select((id+1)*k,ref,fr);assert(delta(L-1,H,az)==(U)k);}else{L=id*k;H=(id+1)*k-1;}assert(L>(U)phase_z);min_support=std::min(min_support,delta(L-1,H,az));U supply=pi_count(H)-pi_count(L-1);supplies[id]=supply;add(ids[id],sink,supply);w[COARSE_BINS]++;}
 w[COARSE_MIN_BIN_SUPPORT]=bins.empty()?0:min_support;
 ix=1;for(auto &[i,S]:incidence){add(0,ix,1);for(U id:S){add(ix,ids[id],1);w[COARSE_EDGES]++;}ix++;}U flow=0;std::vector<int> level(n),it(n);auto dfs=[&](auto&& self,int x,U f)->U{if(x==sink)return f;for(int &i=it[x];i<(int)G[x].size();i++){w[COARSE_FLOW]++;Edge&e=G[x][i];if(e.cap&&level[e.to]==level[x]+1){U z=self(self,e.to,std::min(f,e.cap));if(z){e.cap-=z;G[e.to][e.rev].cap+=z;return z;}}}return 0;};
 while(true){std::fill(level.begin(),level.end(),-1);std::queue<int> Q;Q.push(0);level[0]=0;while(!Q.empty()){int x=Q.front();Q.pop();for(auto e:G[x]){w[COARSE_FLOW]++;if(e.cap&&level[e.to]<0){level[e.to]=level[x]+1;Q.push(e.to);}}}if(level[sink]<0)break;std::fill(it.begin(),it.end(),0);while(U f=dfs(dfs,0,UINT64_MAX))flow+=f;}
 U cut=0;ix=1;for(auto &[i,S]:incidence){if(level[ix]<0)cut++;else for(U id:S)if(level[ids[id]]<0)cut++;ix++;}for(U id:bins)if(level[ids[id]]>=0)cut+=supplies[id];assert(cut==flow);return cut;}
static void print_ops(Ops x){std::cout<<"{";for(int i=0;i<NUM;i++){if(i)std::cout<<",";std::cout<<'"'<<names[i]<<"\":"<<x[i];}std::cout<<"}";}


int main(){std::ios::sync_with_stdio(false);std::cin.tie(nullptr);U B;int n;if(!(std::cin>>B>>n))return 1;assert(B>=16&&root(B,2)<=20000000ULL);make_bank(root(B,2));auto init=w;std::cout<<"{\"schema\":\"PG6_ADAPTIVE_ORDINAL_V1\",\"source_bank_limit\":"<<bank_limit<<",\"source_bank_size\":"<<P.size()<<",\"bank_work\":";print_ops(init);std::cout<<",\"cases\":[";
 for(int i=0;i<n;i++){std::string id;U l,u,z;int theta,k;std::cin>>id>>l>>u>>z>>theta>>k;assert(l>=2&&l<=u&&u<=B&&z<=bank_limit&&z>=root(u,4)&&l>z&&theta<=P[pi0[z]-1]&&k>=4);int a=pi0[z];w={};U r=delta(l-1,u,a);Ops head_work=w;w={};U cap=coarse_cap(l-1,u,a,k,theta,true,false);if(i)std::cout<<",";std::cout<<"{\"id\":\""<<id<<"\",\"L\":"<<l<<",\"U\":"<<u<<",\"z\":"<<z<<",\"theta\":"<<theta<<",\"bin_size\":"<<k<<",\"rough_rank\":"<<r<<",\"raw_coarse_cap\":"<<cap<<",\"best_cap\":"<<std::min(r,cap)<<",\"prime_floor\":"<<(r>cap?r-cap:0)<<",\"head_work\":";print_ops(head_work);std::cout<<",\"operations\":";print_ops(w);std::cout<<"}"<<std::flush;std::cerr<<id<<" head="<<r<<" cap="<<cap<<" floor="<<(r>cap?r-cap:0)<<"\n";}
 std::cout<<"],\"destination_label_queries\":0,\"destination_positions_enumerated\":0,\"complete_cofactor_products_enumerated\":0,\"destination_singleton_locations_emitted\":0,\"prime_rank_cache_size\":"<<pcache.size()<<"}\n";}
