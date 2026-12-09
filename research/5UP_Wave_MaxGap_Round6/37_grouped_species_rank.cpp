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
enum K{BANK_EXT,BANK_MARK,BANK_VISIT,BANK_RANK,TABLE,PHI,PHITAB,PHITERM,PI,PICACHE,PINEW,PISOURCE,S2GROUP,S2IND,S3OUT,S3GROUP,S3IND,DELTA,DELTAZERO,DELTAONE,DELTATAB,DELTATERM,CLIP2,CLIP3,CLIPZERO,CLIPONE,COARSE_OWNER,COARSE_PAIR,COARSE_EDGES,COARSE_BINS,COARSE_FLOW,COARSE_PHASE_REJECT,COARSE_RANK_QUERY,COARSE_RANK_SELECT,COARSE_RANK_STEPS,COARSE_SINGLETON_PROJECTIONS,COARSE_MIN_BIN_SUPPORT,COARSE_COFACTOR_REJECT,COARSE_COFACTOR_TEST,COARSE_RELAXED,NUM};
const char* names[]={"bank_square_extensions","bank_mark_attempts","bank_candidate_visits","bank_rank_entries","source_phi_table_entries","phi_prefix_calls","phi_table_reads","phi_terminal_rank","prime_rank_calls","prime_rank_cache_hits","prime_rank_recursive_states","source_rank_reads","semiprime_quotient_groups","semiprime_source_indices_represented","triprime_outer_sources","triprime_quotient_groups","triprime_middle_indices_represented","rough_delta_calls","equal_endpoint_cancellations","rough_delta_singleton_support","delta_table_reads","delta_terminal_rank","clipped_semiprime_groups","clipped_triprime_middle_groups","empty_quotient_groups","singleton_cofactor_interval_groups","coarse_owner_visits","coarse_middle_prime_visits","coarse_edges","coarse_bins","coarse_flow_edge_visits","coarse_phase_rejections","coarse_rough_rank_queries","coarse_rank_select_calls","coarse_rank_select_steps","coarse_singleton_projection_counts","coarse_min_bin_support","whole_cofactor_phase_rejections","whole_cofactor_phase_tests","relaxed_empty_phase_projections"};
using Ops=std::array<U,NUM>;static Ops w{};
static U root(U x,int e){U l=0,h=1;auto ok=[&](U v){W a=1;for(int i=0;i<e;i++){a*=v;if(a>x)return false;}return true;};while(ok(h))h*=2;while(h-l>1){U m=l+(h-l)/2;if(ok(m))l=m;else h=m;}return l;}
struct Sp{U sq=0,mix=0,cube=0,rep_l=0,rep_g=0,distinct=0;U total()const{return sq+mix+cube+rep_l+rep_g+distinct;}};
static std::vector<int>P;static std::vector<uint32_t> pi0;static std::vector<std::vector<uint32_t>> tab;static U bank_limit;static int tab_a,tab_x;static std::unordered_map<U,U> pcache;
static U pi_count(U x);
static void make_bank(U B){bank_limit=B;std::vector<uint8_t> c(B+1,0);c[0]=c[1]=1;U M=2;P.push_back(2);
 while(M<B){U T=std::min<U>(B,(M+1)*(M+1)-1);w[BANK_EXT]++;for(U p:P){if(p*p>T)break;U start=std::max(p*p,((M+p)/p)*p);if(start<=T){w[BANK_MARK]+=(T-start)/p+1;for(U n=start;n<=T;n+=p)c[n]=1;}}for(U n=M+1;n<=T;n++){w[BANK_VISIT]++;if(!c[n])P.push_back(n);}M=T;}
 pi0.resize(B+1);for(U i=1;i<=B;i++){pi0[i]=pi0[i-1]+!c[i];w[BANK_RANK]++;}tab_a=std::min<int>(80,P.size());tab_x=std::min<U>(65536,B+1);tab.assign(tab_a+1,std::vector<uint32_t>(tab_x));for(int x=0;x<tab_x;x++)tab[0][x]=x;for(int a=1;a<=tab_a;a++)for(int x=0;x<tab_x;x++){tab[a][x]=tab[a-1][x]-tab[a-1][x/P[a-1]];w[TABLE]++;}}
static U phi(U x,int a){w[PHI]++;if(!x||!a)return x;if(x<=(U)P[a-1])return 1;if(a<=tab_a&&x<(U)tab_x){w[PHITAB]++;return tab[a][x];}if(x<=bank_limit&&(U)P[a-1]*P[a-1]>x){w[PHITERM]++;return pi0[x]-a+1;}return phi(x,a-1)-phi(x/P[a-1],a-1);}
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
static U delta(U v,U u,int a){w[DELTA]++;assert(u>=v);if(u==v){w[DELTAZERO]++;return 0;}if(u-v==1)w[DELTAONE]++;if(!a)return u-v;if(u<=(U)P[a-1])return v==0?1:0;if(a<=tab_a&&u<(U)tab_x){w[DELTATAB]++;return tab[a][u]-tab[a][v];}if(u<=bank_limit&&(U)P[a-1]*P[a-1]>u){w[DELTATERM]++;return pi0[u]-pi0[std::max<U>(v,P[a-1])]+(v==0);}U p=P[a-1],aa=delta(v,u,a-1),bb=delta(v/p,u/p,a-1);assert(aa>=bb);return aa-bb;}
static Sp diff(Sp b,Sp a){assert(b.sq>=a.sq&&b.mix>=a.mix&&b.cube>=a.cube&&b.rep_l>=a.rep_l&&b.rep_g>=a.rep_g&&b.distinct>=a.distinct);return {b.sq-a.sq,b.mix-a.mix,b.cube-a.cube,b.rep_l-a.rep_l,b.rep_g-a.rep_g,b.distinct-a.distinct};}

// Difference of ordered-index sums max(i,t) on an interval of source ranks.
static U maxsum(U i,U j,U t){U h=std::min(j,std::max(i,t));return (h-i)*t+isum(h,j);}
static U pair_clip(U v,U u,U i,U b,bool triple){U n=0;for(;i<b;){U q=P[i],V=v/q,H=u/q;U last=u/H;if(V)last=std::min(last,v/V);U j=std::upper_bound(P.begin()+i,P.begin()+b,last)-P.begin();assert(j>i);w[triple?CLIP3:CLIP2]++;if(H==V)w[CLIPZERO]++;else{w[CLIPONE]+=H-V==1;U a=pi_count(V),c=pi_count(H);assert(c>=j);n+=(j-i)*c-maxsum(i,j,a);}i=j;}return n;}
static Sp species_clip(U v,U u,int a){Sp s;U b=pi_count(root(u,2)),c=pi_count(root(u,3));if(b<=(U)a)return s;s.sq=b-std::max<U>(a,pi_count(root(v,2)));U two=pair_clip(v,u,a,b,false);assert(two>=s.sq);s.mix=two-s.sq;if(c<=(U)a)return s;s.cube=c-std::max<U>(a,pi_count(root(v,3)));U three=0;
 for(U i=a;i<c;i++){U V=v/P[i],H=u/P[i];if(V==H){w[CLIPZERO]++;continue;}U d=pi_count(root(H,2));assert(d>i);w[S3OUT]++;U hi=pi_count(H/P[i]),lo=std::max<U>(i+1,pi_count(V/P[i]));if(hi>lo)s.rep_l+=hi-lo;lo=std::max<U>(i+1,pi_count(root(V,2)));if(d>lo)s.rep_g+=d-lo;three+=pair_clip(V,H,i,d,true);}assert(three>=s.cube+s.rep_l+s.rep_g);s.distinct=three-s.cube-s.rep_l-s.rep_g;return s;}
// Coarse cofactor-bin upper capacity. Each factor exceeds half the span, hence
// any fixed prime is used by at most one distinct composite in the window.
// No prime membership test at a particular cofactor value: all GPF supply
// queries use whole bins of >=8 integers. Source phases use a virtual wheel.
struct Edge{int to,rev;U cap;};

// Variable physical-width bins, each of k exact rough cofactor ordinal slots.
// Membership is projected to a bin by rank bounds. No individual g prime test.
static U coarse_cap(U v,U u,int a,int k,int phase_z,bool ordinal,bool relax=false){assert((ordinal?k>=4:k>=8)&&a<(int)P.size()&&2ULL*P[a]>u-v-1&&phase_z<=P[a-1]);U b=pi_count(root(u,2)),c=pi_count(root(u,3));std::map<U,std::set<U>> incidence;std::set<U> bins;int az=pi0[phase_z];
 auto rr=[&](U x){w[COARSE_RANK_QUERY]++;return phi(x,az);};
 auto select=[&](U idx){w[COARSE_RANK_SELECT]++;U l=0,h=std::max<U>(2,idx);while(rr(h)<idx){h*=2;w[COARSE_RANK_STEPS]++;}while(h-l>1){U m=l+(h-l)/2;w[COARSE_RANK_STEPS]++;if(rr(m)>=idx)h=m;else l=m;}return h;};
 auto project=[&](U i,U den,U gfloor){U lo=std::max(gfloor,v/den+1),hi=u/den;if(lo>hi)return;U f=rr(lo-1),t=rr(hi);assert(t>=f);if(t==f){if(relax&&lo+(lo%2==0)<=hi){incidence[i].insert(f/k);bins.insert(f/k);w[COARSE_RELAXED]++;}else w[COARSE_PHASE_REJECT]++;return;}w[COARSE_SINGLETON_PROJECTIONS]+=t-f==1;
 if(ordinal){for(U id=f/k;id<=(t-1)/k;id++){incidence[i].insert(id);bins.insert(id);}}else{
 for(U id=lo/k;id<=hi/k;id++){U L=std::max(lo,id*k),H=std::min(hi,(id+1)*k-1);if(rr(H)==rr(L-1))continue;incidence[i].insert(id);bins.insert(id);}}};
 for(U i=a;i<b;i++){w[COARSE_OWNER]++;U V=v/P[i],H=u/P[i];if(V==H)continue;w[COARSE_COFACTOR_TEST]++;if(!relax&&rr(H)==rr(V)){w[COARSE_COFACTOR_REJECT]++;continue;}project(i,P[i],P[i]);if(i<c){U d=pi_count(root(H,2));for(U j=i;j<d;j++){w[COARSE_PAIR]++;project(i,(U)P[i]*P[j],P[j]);}}}
 int sink=1+incidence.size()+bins.size(),n=sink+1;std::vector<std::vector<Edge>> G(n);auto add=[&](int x,int y,U cap){G[x].push_back({y,(int)G[y].size(),cap});G[y].push_back({x,(int)G[x].size()-1,0});};std::map<U,int> ids;std::map<U,U> supplies;int ix=1+incidence.size();U min_support=UINT64_MAX;for(U id:bins){ids[id]=ix++;U L,H;if(ordinal){L=select(id*k+1);H=select((id+1)*k);assert(rr(H)-rr(L-1)==(U)k);}else{L=id*k;H=(id+1)*k-1;}assert(L>(U)phase_z);min_support=std::min(min_support,rr(H)-rr(L-1));U supply=pi_count(H)-pi_count(L-1);supplies[id]=supply;add(ids[id],sink,supply);w[COARSE_BINS]++;}
 w[COARSE_MIN_BIN_SUPPORT]=bins.empty()?0:min_support;
 ix=1;for(auto &[i,S]:incidence){add(0,ix,1);for(U id:S){add(ix,ids[id],1);w[COARSE_EDGES]++;}ix++;}U flow=0;std::vector<int> level(n),it(n);auto dfs=[&](auto&& self,int x,U f)->U{if(x==sink)return f;for(int &i=it[x];i<(int)G[x].size();i++){w[COARSE_FLOW]++;Edge&e=G[x][i];if(e.cap&&level[e.to]==level[x]+1){U z=self(self,e.to,std::min(f,e.cap));if(z){e.cap-=z;G[e.to][e.rev].cap+=z;return z;}}}return 0;};
 while(true){std::fill(level.begin(),level.end(),-1);std::queue<int> Q;Q.push(0);level[0]=0;while(!Q.empty()){int x=Q.front();Q.pop();for(auto e:G[x]){w[COARSE_FLOW]++;if(e.cap&&level[e.to]<0){level[e.to]=level[x]+1;Q.push(e.to);}}}if(level[sink]<0)break;std::fill(it.begin(),it.end(),0);while(U f=dfs(dfs,0,UINT64_MAX))flow+=f;}
 U cut=0;ix=1;for(auto &[i,S]:incidence){if(level[ix]<0)cut++;else for(U id:S)if(level[ids[id]]<0)cut++;ix++;}for(U id:bins)if(level[ids[id]]>=0)cut+=supplies[id];assert(cut==flow);return cut;}
static void print_ops(Ops x){std::cout<<"{";for(int i=0;i<NUM;i++){if(i)std::cout<<",";std::cout<<'"'<<names[i]<<"\":"<<x[i];}std::cout<<"}";}

int main(){std::ios::sync_with_stdio(false);std::cin.tie(nullptr);U B;int n;if(!(std::cin>>B>>n))return 1;assert(B>=16);assert(root(B,2)<=20000000ULL);make_bank(root(B,2));auto init=w;std::cout<<"{\"schema\":\"PG6_GROUPED_SPECIES_RANK_V2\",\"source_bank_limit\":"<<bank_limit<<",\"source_bank_size\":"<<P.size()<<",\"bank_work\":";print_ops(init);std::cout<<",\"cases\":[";
 for(int i=0;i<n;i++){std::string id,mode;U l,u,z;std::cin>>id>>l>>u>>z>>mode;assert(l>=2&&l<=u&&u<=B&&z<=bank_limit&&z>=root(u,4)&&l>z);int a=pi0[z];w={};U r;if(mode=="prefix"||mode=="clip_prefix"||mode=="coarse"||mode=="ordinal"||mode=="ordinal_relax"||mode=="ordinal_one"){U rv=phi(l-1,a),ru=phi(u,a);assert(ru>=rv);r=ru-rv;}else{assert(mode=="delta"||mode=="clip"||mode=="ordinal_delta"||mode=="ordinal_one_delta");r=delta(l-1,u,a);}if(i)std::cout<<",";std::cout<<"{\"id\":\""<<id<<"\",\"L\":"<<l<<",\"U\":"<<u<<",\"z\":"<<z<<",\"mode\":\""<<mode<<"\",\"rough_rank\":"<<r;
 if(mode=="coarse"||mode=="ordinal"||mode=="ordinal_delta"||mode=="ordinal_relax"||mode=="ordinal_one"||mode=="ordinal_one_delta"){std::cout<<",\"rough_operations\":";print_ops(w);std::cout<<",\"coarse_caps\":[";bool first=true;U best=r;bool ord=mode!="coarse";bool one=(mode=="ordinal_one"||mode=="ordinal_one_delta");for(int k:ord?(one?std::vector<int>{4}:std::vector<int>{4,8}):std::vector<int>{8,16})for(int pz:one?std::vector<int>{43}:std::vector<int>{2,7,13,19,29,43}){if(pz>(int)z)continue;w={};U cap=coarse_cap(l-1,u,a,k,pz,ord,mode=="ordinal_relax");best=std::min(best,cap);if(!first)std::cout<<",";first=false;std::cout<<"{\"bin_size\":"<<k<<",\"phase_cutoff\":"<<pz<<",\"ordinal_bins\":"<<(ord?"true":"false")<<",\"cap\":"<<cap<<",\"floor\":"<<(r>cap?r-cap:0)<<",\"operations\":";print_ops(w);std::cout<<"}";}std::cout<<"],\"best_cap\":"<<best<<",\"prime_floor\":"<<r-best;std::cerr<<id<<" head="<<r<<" cap="<<best<<" floor="<<r-best<<"\n";}
 else{auto s=(mode=="clip"||mode=="clip_prefix")?species_clip(l-1,u,a):diff(species_prefix(u,a),species_prefix(l-1,a));assert(r>=s.total());U rank=r-s.total();std::cout<<",\"prime_rank\":"<<rank<<",\"composite_cap\":"<<s.total()<<",\"species\":{\"SQ_A\":"<<s.sq<<",\"P_2\":"<<s.mix<<",\"C_A\":"<<s.cube<<",\"SQ_P_LPF_repeated\":"<<s.rep_l<<",\"P_SQ_GPF_repeated\":"<<s.rep_g<<",\"P_3\":"<<s.distinct<<"},\"operations\":";print_ops(w);std::cerr<<id<<" head="<<r<<" cap="<<s.total()<<" primes="<<rank<<"\n";}
 std::cout<<"}"<<std::flush;}
 std::cout<<"],\"destination_label_queries\":0,\"destination_positions_enumerated\":0,\"complete_cofactor_products_enumerated\":0,\"destination_singleton_locations_emitted\":0,\"prime_rank_cache_size\":"<<pcache.size()<<"}\n";}
