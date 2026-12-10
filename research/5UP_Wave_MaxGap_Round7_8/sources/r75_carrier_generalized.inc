// Round 7.5: exact finite certificate research; no target-prime lookup in forecasts.
// Native square bank, periodic rank, source-only group supply, and #172 signed strip.
#include "../inputs/Borma_Round7_5_Toolkit/tools/eft_coset_prefix_accelerator.hpp"
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <array>
using namespace eft_r75;
using U=U64; using I=I128;
using M=std::map<std::string,U>;
static void obj(const M &m){std::cout<<"{";bool f=true;for(auto &[k,v]:m){if(!f)std::cout<<",";f=false;std::cout<<'"'<<k<<"\":"<<v;}std::cout<<"}";}
static U ceildiv(U x,U y){return x/y+(x%y!=0);}
static U lo_odd(U x){return x+(x%2==0);}
static U csqrt(U x){U r=exact_iroot(x,2);return r+(r*r!=x);}
struct PairHash{size_t operator()(const std::pair<U,U>&p)const{return std::hash<U>{}(p.first)^(std::hash<U>{}(p.second)*0x9e3779b97f4a7c15ULL);}};
struct Rank:FrozenPrefixAccelerator {
 M ops,setup; std::vector<std::vector<uint32_t>> tab;
 std::map<int,std::unordered_map<U,U>> pmemo;
 std::map<int,std::unordered_map<std::pair<U,U>,U,PairHash>> dmemo;
 std::unordered_map<U,U> species_cache;
 std::vector<U> units7;
 bool species_supply=false;
 void start(U B,int depth){
  init(B,depth); // toolkit native bank and prefix tables, unmodified
  setup["bank_candidate_visits"]=B-2;setup["bank_rank_entries"]=B;
  for(U m=2;m<B;){U t=std::min(B,(m+1)*(m+1)-1);setup["bank_square_extensions"]++;for(U p:primes){if(p*p>t)break;setup["bank_stage_prime_visits"]++;setup["bank_counter_reconstruction_prime_visits"]++;U l=std::max(p,m/p+1);if(t/p>=l)setup["bank_mark_attempts"]+=t/p-l+1;}m=t;}
  for(int a=1;a<=depth;a++){setup["periodic_table_entries"]+=periods[a]+1;for(int k=0;k<a;k++){setup["periodic_mark_attempts"]+=periods[a]/primes[k];setup["periodic_counter_reconstruction_visits"]++;}}
  // Same small-x rank cache as R6. It is a cache threshold, not a prime cutoff.
  U n=std::min<U>(65536,B+1);int a=std::min<int>(80,primes.size());tab.assign(a+1,std::vector<uint32_t>(n));for(U x=0;x<n;x++)tab[0][x]=x;
  setup["small_rank_table_entries"]=n*(a+1);
  for(int j=1;j<=a;j++)for(U x=0;x<n;x++)tab[j][x]=tab[j-1][x]-tab[j-1][x/primes[j-1]];
  
  if(depth==7){for(U r=1;r<=periods[7];r++){setup["ordinal_unit_table_visits"]++;if(prefix_tables[7][r]!=prefix_tables[7][r-1])units7.push_back(r);}assert(units7.size()==totients[7]);}
 }
 void reset(){ops.clear();pmemo.clear();dmemo.clear();species_cache.clear();}
 U f(U x,int a){ops["phi_calls"]++;if(!x||!a)return x;if(x<=primes[a-1])return 1;
  if(a<=frozen_depth){ops["phi_periodic_folds"]++;return phi_periodic(x,a);}
  if(a<(int)tab.size()&&x<tab[0].size()){ops["phi_small_table_reads"]++;return tab[a][x];}
  if(x<=bank_limit&&(U)primes[a-1]*primes[a-1]>x){ops["phi_terminal_bank"]++;return pi0[x]-a+1;}
  auto &m=pmemo[a];auto it=m.find(x);if(it!=m.end()){ops["phi_memo_hits"]++;return it->second;}
  U p=primes[a-1],v=f(x,a-1)-f(x/p,a-1);m.emplace(x,v);ops["phi_memo_entries"]++;return v;
 }
 U diff(U v,U u,int a){ops["delta_calls"]++;assert(v<=u);if(v==u){ops["delta_equal_zero"]++;return 0;}if(u-v==1)ops["delta_support_one"]++;if(!a)return u-v;if(u<=primes[a-1])return v==0;
  if(a<=frozen_depth){ops["delta_periodic_folds"]++;return phi_periodic(u,a)-phi_periodic(v,a);}
  if(a<(int)tab.size()&&u<tab[0].size()){ops["delta_small_table_reads"]++;return tab[a][u]-tab[a][v];}
  if(u<=bank_limit&&(U)primes[a-1]*primes[a-1]>u){ops["delta_terminal_bank"]++;return pi0[u]-pi0[std::max<U>(v,primes[a-1])]+(v==0);}
  auto &m=dmemo[a];auto key=std::make_pair(v,u);auto it=m.find(key);if(it!=m.end()){ops["delta_memo_hits"]++;return it->second;}
  U p=primes[a-1],aa=diff(v,u,a-1),bb=diff(v/p,u/p,a-1);assert(aa>=bb);U n=aa-bb;m.emplace(key,n);ops["delta_memo_entries"]++;return n;
 }
 U rankpi(U x){ops["pi_count_calls"]++;if(x<=bank_limit){ops["pi_source_reads"]++;return pi0[x];}auto it=species_cache.find(x);if(it!=species_cache.end()){ops["pi_cache_hits"]++;return it->second;}ops["pi_recursive_states"]++;
  int a=pi0[exact_iroot(x,4)];U b=pi0[exact_iroot(x,2)],c=pi0[exact_iroot(x,3)];U rough=f(x,a),two=0,three=0;
  for(U i=a;i<b;){U t=x/primes[i],j=std::upper_bound(primes.begin()+i,primes.begin()+b,x/t)-primes.begin();assert(j>i);U k=rankpi(t);assert(k>=j);two+=(j-i)*k-isum(i,j);ops["species_two_groups"]++;ops["species_two_indices"]+=j-i;i=j;}
  for(U i=a;i<c;i++){ops["species_three_outer"]++;U t=x/primes[i],d=pi0[exact_iroot(t,2)];for(U j=i;j<d;){U q=t/primes[j],e=std::upper_bound(primes.begin()+j,primes.begin()+d,t/q)-primes.begin();assert(e>j);U k=rankpi(q);assert(k>=e);three+=(e-j)*k-isum(j,e);ops["species_three_groups"]++;ops["species_three_indices"]+=e-j;j=e;}}
  assert(rough>=1+two+three);U ans=rough-1-two-three+a;species_cache.emplace(x,ans);return ans;
 }
 // Exact GROUP cardinality by native square-onset strike union, never a label query.
 // Not free: all source visits, cofactor slots, attempted strikes and fresh strikes metered.
 U group_supply(U l,U h){assert(l<=h);ops["group_supply_queries"]++;if(species_supply)return rankpi(h)-rankpi(l-1);
  if(h<=bank_limit){ops["group_supply_bank_rank_reads"]+=2;return pi0[h]-pi0[l-1];}
  assert(exact_iroot(h,2)<=bank_limit);
  std::vector<uint8_t> alive(h-l+1,1);ops["group_supply_slot_allocations"]+=alive.size();U count=alive.size();if(l==1){alive[0]=0;count--;}
  for(U q:primes){if(q*q>h)break;ops["group_supply_source_visits"]++;U s=std::max(q*q,ceildiv(l,q)*q);if(s<=h){for(U x=s;x<=h;x+=q){ops["group_supply_strike_attempts"]++;if(alive[x-l]){alive[x-l]=0;count--;ops["group_supply_fresh_strikes"]++;}}}}
  return count;
 }
 U select(U idx,U ref,U fr,int az){ops["rank_select_calls"]++;assert(idx>0);
  if(az<=frozen_depth&&az==7&&frozen_depth==7){ops["rank_select_periodic_reads"]++;return ((idx-1)/units7.size())*periods[7]+units7[(idx-1)%units7.size()];}
  auto at=[&](U x){return x>=ref?fr+diff(ref,x,az):fr-diff(x,ref,az);};U l,h,s=1;
  if(idx>fr){l=ref;h=ref+s;while(at(h)<idx){s*=2;h=ref+s;ops["rank_select_steps"]++;}}
  else{h=ref;l=ref>s?ref-s:0;while(at(l)>=idx){s*=2;l=ref>s?ref-s:0;ops["rank_select_steps"]++;}}
  while(h-l>1){U m=l+(h-l)/2;ops["rank_select_steps"]++;if(at(m)>=idx)h=m;else l=m;}return h;
 }
};
struct Carrier{
 U L,H,A,z;std::vector<U> slots;std::set<U> r4,r6,r7;M work; std::vector<std::array<U,4>> stages;
 Carrier(Rank&r,U l,U h,U a,U zz):L(l),H(h),A(a),z(zz){assert(A%30==0&&L>z&&z>=7&&z<=r.bank_limit);assert(z<=exact_iroot(H,2));
  // Native parity carrier. Retain (t_wave,r_slot,c_copy,a_unit); no target prime query.
  for(U x=lo_odd(L);x<=H;x+=2){slots.push_back(x);work["initial_odd_slots"]++;}
  work["retired_even_slots"]=(H-L+1)-slots.size();U initial=slots.size();
  for(U q:r.primes){if(q>z)break;if(q==2)continue;U before=slots.size();size_t j=0;for(U x:slots){work["surviving_slot_phase_tests"]++;U base=A%210==0?210:30,t=x/A,s=x%A,c=s/base,a0=s%base;assert((t*(A/base)+c)*base+a0==x);if(q*q<=x&&((t%q)*(A%q)+s%q)%q==0){work["fresh_lpf_debits"]++;continue;}slots[j++]=x;}slots.resize(j);stages.push_back({q,before,before-j,j});assert(before==j+stages.back()[2]);}
  assert(initial==slots.size()+work["fresh_lpf_debits"]);
  for(U x:slots){r4.insert(x%210);r6.insert(x%30030);r7.insert(x%510510);work["residue_insertions"]+=3;}
 }
 const std::set<U>& residues(int depth)const{return depth==4?r4:depth==6?r6:r7;}
};
struct Cut {
 Rank &r;Carrier &C;U v,u,z,theta,k,W;int az,occ_depth;bool lock;U groupmod;std::map<U,std::set<U>> inc;std::map<U,U> caps;std::map<U,std::pair<U,U>> refs;std::map<U,U> rankcache;
 Cut(Rank&rr,Carrier&cc,U th,U kk,bool ll,U gm=0):r(rr),C(cc),v(C.L-1),u(C.H),z(C.z),theta(th),k(kk),W(r.periods[std::min(r.frozen_depth,C.z<13?4:C.z<17?6:7)]),az(r.pi0[theta]),occ_depth(std::min(r.frozen_depth,C.z<13?4:C.z<17?6:7)),lock(ll),groupmod(gm){assert(theta<=z&&z>=exact_iroot(u,4)&&2*(z+1)>u-v-1);assert(k>=4);}
 U rr(U x){r.ops["rough_rank_queries"]++;auto i=rankcache.find(x);if(i!=rankcache.end()){r.ops["rough_rank_cache_hits"]++;return i->second;}U f=r.f(x,az);rankcache.emplace(x,f);return f;}
 // All tail factors odd and short cell gives at most one odd cofactor. This is
 // explicitly support-one residue work (W>span makes it an implicit address).
 bool occupied(U den,U lo,U hi){if(lo>hi)return false;U g=lo_odd(lo);if(g>hi)return false;assert(g+2>hi);if(!lock)return true;r.ops["occupancy_phase_tests"]++;U res=(den%W)*(g%W)%W;bool hit=C.residues(occ_depth).count(res);if(!hit)r.ops["occupancy_rejections"]++;return hit;}
 bool project(U node,U den,U gf){U l=std::max(gf,v/den+1),h=u/den;if(l>h)return false;r.ops["projection_intervals"]++;if(lock&&!occupied(den,l,h))return false;U n=r.diff(l-1,h,az);if(!n){r.ops["phase_rejections"]++;return false;}U f=rr(l-1);r.ops["support_one_projections"]+=(n==1);for(U b=f/k;b<=(f+n-1)/k;b++){inc[node].insert(b);refs.emplace(b,std::make_pair(l-1,f));}return true;}
 // Explicit diagonal lattice bands for q >= 3/4 floor sqrt(U), b=c=1.
 // No prime-label loop in that band; rank-filtered integer q candidates, all metered.
 void tilt(U qlo,U qhi){if(qlo>qhi)return;assert(qlo>z&&U128(qlo)*qlo*qlo>u);U t0=csqrt(4*C.L); // least EVEN t >= ceil sqrt(4L)
  t0+=t0%2;U t1=qlo+u/qlo;
  for(U t=t0;t<=t1;t+=2){r.ops["tilted_diagonals_visited"]++;I a=I(t)*t-4*I(u),b=I(t)*t-4*I(C.L);if(b<0)continue;U dl=a<=0?0:csqrt((U)a),dh=exact_iroot((U)b,2);if(dl>dh)continue;
   // q=(t-d)/2, d>=0, q<=g, odd q,g. Bound by q band and proper square onset.
   U l=std::max(qlo,ceildiv(t-std::min(t,dh),2)),h=std::min(qhi,(t-dl)/2);if(l>h)continue;r.ops["tilted_nonempty_q_intervals"]++;
   U q=lo_odd(l);if(q>h)continue;U support=(h-q)/2+1;r.ops["tilted_lattice_points"]+=support;r.ops["tilted_support_one_intervals"]+=(support==1);
   // Thin-band lattice positions may be singleton: charge them and distinguish
   // source-rank lookup (known bank) from target primality. No concealed compression.
   U node=(U(1)<<63)+(t-t0)/64;for(;q<=h;q+=2){U g=t-q;assert(g>=q&&quadratic_strip_contains(1,1,q,g,C.L,u));r.ops["tilted_square_band_checks"]++;if(lock&&!occupied(q,g,g))continue;r.ops["tilted_source_rank_reads"]+=2;if(r.pi0[q]==r.pi0[q-1])continue; // source-only
    if(project(node,q,q)){caps[node]++;r.ops["tilted_admitted_lattice_points"]++;}
   }
  }
 }
 // Interval-only tilted receiver: q supply from aggregate bank ranks, never iterate q labels.
 U root_meter(U x){r.ops["tilted_root_queries"]++;if(!x)return 0;r.ops["tilted_root_bitwidth_queries"]++;U l=0,h=U(1)<<((64-__builtin_clzll(x)+1)/2),n=0;while(h-l>1){U m=l+(h-l)/2;n++;if(U128(m)*m<=x)l=m;else h=m;}r.ops["tilted_root_comparisons"]+=n;return l;}
 bool project_g_range(U node,U l,U h){if(l>h)return false;r.ops["tilted_gpf_range_projections"]++;U n=r.diff(l-1,h,az);if(!n)return false;U f=rr(l-1);for(U b=f/k;b<=(f+n-1)/k;b++){inc[node].insert(b);refs.emplace(b,std::make_pair(l-1,f));}return true;}
 void aggregate_strip(U qlo,U qhi,U b,U band){
  if(qlo>qhi)return;
  assert(qlo>z&&U128(qlo)*qlo*qlo>u&&b>0);
  // c=1; t=b*q+g, d=2*b*q-t. Both signed lobes included.
  U rad=4*b*C.L,t0=root_meter(rad);if(t0*t0<rad)t0++;U parity=(b+1)%2;t0+=(t0%2!=parity);
  U t1=std::max(b*qlo+ceildiv(u,qlo),b*qhi+ceildiv(u,qhi));
  for(U t=t0;t<=t1;t+=2){r.ops["tilted_diagonals_visited"]++;I low=I(t)*t-4*I(b)*u,high=I(t)*t-4*I(b)*C.L;if(high<0)continue;
   U dh=root_meter((U)high),dl=0;if(low>0){dl=root_meter((U)low);dl+=(U128(dl)*dl<(U)low);}if(dl>dh)continue;
   U node=(U(1)<<63)+band*1000000000000ULL+(t-t0)/64;
   auto part=[&](I d0,I d1){if(d0>d1)return;r.ops["tilted_signed_lobes"]++;assert(I(t)+d0>=0);U l=std::max(qlo,ceildiv((U)(I(t)+d0),2*b)),h=std::min({qhi,(U)(I(t)+d1)/(2*b),t/(b+1)});if(l>h)return;
    l=lo_odd(l);if(h%2==0)h--;if(l>h)return;r.ops["tilted_nonempty_q_intervals"]++;U support=(h-l)/2+1;r.ops["tilted_lattice_points_represented"]+=support;r.ops["tilted_support_one_intervals"]+=(support==1);r.ops["tilted_source_rank_reads"]+=2;U qcap=r.pi0[h]-r.pi0[l-1];if(!qcap)return;
    // Every possible g lies in this projected interval; no per-q location test.
    if(project_g_range(node,t-b*h,t-b*l))caps[node]+=qcap;
   };part(-I(dh),-I(dl));part(std::max<I>(1,dl),dh);
  }
 }
 U run(int tilt_mode=0){U sq=exact_iroot(u,2),b=r.pi0[sq],c=r.pi0[exact_iroot(u,3)],a=r.pi0[z],bound=tilt_mode==4?ceildiv(sq,10):tilt_mode==3?ceildiv(9*sq,10):tilt_mode?3*sq/4:sq+1;if(tilt_mode)bound=std::max<U>(z+1,bound);
  // Complete sorted two/three-factor cover including pure squares/cubes and repeats.
  for(U i=a;i<b;i++){U p=r.primes[i];if(p>=bound)break;r.ops["lpf_units_visited"]++;U l=v/p+1,h=u/p;if(l>h)continue;r.ops["whole_cofactor_intervals"]++;if(lock&&!occupied(p,l,h))continue;
   if(r.diff(l-1,h,az)==0){r.ops["whole_cofactor_phase_rejections"]++;continue;}
   U node=groupmod?p%groupmod:i;bool ok=project(node,p,p);
   if(i<c){U d=r.pi0[exact_iroot(h,2)];for(U j=i;j<d;j++){r.ops["middle_prime_visits"]++;ok=project(node,p*(U)r.primes[j],r.primes[j])||ok;}}
   if(ok)caps[node]++;
  }
  if(tilt_mode==1)tilt(bound,sq);
  if(tilt_mode==2||tilt_mode==3)aggregate_strip(bound,sq,1,0);
  if(tilt_mode==4){U l=bound;for(int j=3;j>=0;j--){U hi=j==0?sq:std::min(sq,sq/(U(1)<<j));if(l<=hi){aggregate_strip(l,hi,U(1)<<(2*j),j);l=hi+1;}}assert(l==sq+1);}
  int n=1+inc.size()+refs.size()+1,sink=n-1,ix=1+(int)inc.size();ExactDinic flow(n);std::map<U,int> ids;std::map<U,U> supplies;
  for(auto &[id,ref]:refs){ids[id]=ix++;U l=r.select(id*k+1,ref.first,ref.second,az),h=r.select((id+1)*k,ref.first,ref.second,az);assert(r.diff(l-1,h,az)==k);U supply=h>theta?r.group_supply(std::max(l,theta+1),h):0;assert(supply<=k);supplies[id]=supply;flow.add_edge(ids[id],sink,supply);r.ops["gpf_bins"]++;}
  ix=1;for(auto &[node,S]:inc){U cap=caps.at(node);flow.add_edge(0,ix,cap);for(U id:S){flow.add_edge(ix,ids.at(id),cap);r.ops["cut_edges"]++;}ix++;}
  std::vector<int> levels;U f=flow.max_flow(0,sink,levels),cut=0;ix=1;for(auto &[node,S]:inc){U cap=caps.at(node);if(levels[ix]<0)cut+=cap;else for(U id:S)if(levels[ids.at(id)]<0)cut+=cap;ix++;}for(auto &[id,supply]:supplies)if(levels[ids.at(id)]>=0)cut+=supply;assert(f==cut);r.ops["flow_edge_visits"]+=flow.edge_visits;r.ops["active_left_blocks"]=inc.size();r.ops["raw_cut_verified"]=cut;return cut;
 }
};
static void centered(U N,int depth,int theta,bool lock,int tilt,U group,bool species){U T=N*(N+1),h=2*exact_iroot(N,2),L=T-h,H=T+h,z=2*h+1;Rank r;r.start(exact_iroot(H,2),depth);r.species_supply=species;Carrier C(r,L,H,510510,z);r.reset();Cut c(r,C,theta,4,lock,group);U cap=c.run(tilt);U R=C.slots.size();M m={{"N",N},{"L",L},{"U",H},{"head_z",z},{"theta",(U)theta},{"depth",(U)depth},{"lock",lock},{"tilt",(U)tilt},{"groupmod",group},{"species_supply",species},{"R",R},{"raw_cap",cap},{"cap",std::min(R,cap)},{"floor",R-std::min(R,cap)},{"occupied_W4",C.r4.size()},{"occupied_W6",C.r6.size()},{"occupied_W7",C.r7.size()},{"A",C.A},{"W",210},{"Gamma",C.A/210},{"target_label_queries",0},{"physical_head_slots_materialized",R}};
 std::cout<<"{\"case\":";obj(m);std::cout<<",\"setup\":";obj(r.setup);std::cout<<",\"head\":";obj(C.work);std::cout<<",\"operations\":";obj(r.ops);std::cout<<",\"promotion_steps\":[";bool f=true;for(auto &s:C.stages){if(!f)std::cout<<",";f=false;std::cout<<"["<<s[0]<<","<<s[1]<<","<<s[2]<<","<<s[3]<<"]";}std::cout<<"]}\n";
}
static void sumops(M&x,const M&y){for(auto &[k,v]:y)x[k]+=v;}
static void wave(U A,U count){assert(A%210==0&&count>=1);Rank r;r.start(exact_iroot(A*count-1,2),7);M work,head,metrics;std::vector<U> floors,rs,caps,old;U minfloor=UINT64_MAX,prefix=0,firstdead=count;
 // j=0 includes explicit prime 3 (prime seed; no target query), not an ordinal extrapolation.
 floors.push_back(1);rs.push_back(0);caps.push_back(0);minfloor=1;prefix=1;metrics["explicit_seed_frames"]=1;
 for(U j=1;j<count;j++){U L=j*A,H=(j+1)*A-1;U z=std::min<U>(A/2+1,std::max<U>(7,exact_iroot(L,2)/2));assert(z>=exact_iroot(H,4)&&z<=exact_iroot(L,2));U totalR=0,totalcap=0,totalfloor=0;std::vector<U> live;
  for(U l=L;l<=H;){U h=std::min(H,l+2*z+1);Carrier C(r,l,h,A,z);totalR+=C.slots.size();live.insert(live.end(),C.slots.begin(),C.slots.end());sumops(head,C.work);metrics["subwave_cells"]++;
   r.ops.clear();Cut c(r,C,std::min<U>(43,z),4,true);U cap=std::min<U>(C.slots.size(),c.run());sumops(work,r.ops);
   if(cap==C.slots.size()&&C.slots.size()&&z>43){r.ops.clear();Cut c2(r,C,std::min<U>(127,z),4,true);cap=std::min(cap,c2.run());sumops(work,r.ops);metrics["adaptive_cells"]++;}
   totalcap+=cap;totalfloor+=C.slots.size()-cap;l=h+1;
  }
  if(j>1){U common=0;size_t a=0,b=0;while(a<old.size()&&b<live.size()){metrics["esr6_merge_comparisons"]++;U x=old[a]+A,y=live[b];if(x==y){common++;a++;b++;}else if(x<y)a++;else b++;}U loss=old.size()-common,gain=live.size()-common;assert(live.size()+loss==old.size()+gain);metrics["esr6_balances"]++;metrics["esr6_gain"]+=gain;metrics["esr6_loss"]+=loss;}
  old=std::move(live);assert(totalR==totalcap+totalfloor);floors.push_back(totalfloor);rs.push_back(totalR);caps.push_back(totalcap);if(totalfloor==0&&firstdead==count)firstdead=j;if(firstdead==count)prefix=j+1;minfloor=std::min(minfloor,totalfloor);metrics["positive_frames"]+=totalfloor>0;
 }
 metrics["A"]=A;metrics["H_parity"]=A/2;metrics["delta"]=0;metrics["requested_frames"]=count;metrics["certified_live_prefix"]=prefix;metrics["first_uncertified_frame_or_count"]=firstdead;metrics["minimum_floor_including_seed"]=minfloor;metrics["positive_frames"]++;metrics["target_label_queries"]=0;
 auto arr=[](const std::vector<U>&a){std::cout<<"[";for(size_t i=0;i<a.size();i++){if(i)std::cout<<",";std::cout<<a[i];}std::cout<<"]";};std::cout<<"{\"metrics\":";obj(metrics);std::cout<<",\"setup\":";obj(r.setup);std::cout<<",\"operations\":";obj(work);std::cout<<",\"head\":";obj(head);std::cout<<",\"floors\":";arr(floors);std::cout<<",\"R\":";arr(rs);std::cout<<",\"caps\":";arr(caps);std::cout<<"}\n";
}
// Goldbach reflected M3: same radius set, sorted factors, group supplies. No
// LPF/GPF cap-one assumption on this wide carrier. Per-denominator multiplicity
// and per-bin min(allowed rough cofactor count, group prime supply) give upper cap.
static U inverse_prime(U d,U q,M&ops){assert(d%q);U base=d%q,n=q-2,out=1;while(n){if(n%2){out=out*base%q;ops["inverse_mod_multiplies"]++;}base=base*base%q;ops["inverse_mod_multiplies"]++;n/=2;}assert(out*(d%q)%q==1);return out;}
static void goldbach(U E,U z){assert(E%2==0&&E>=100&&z>=17&&z<exact_iroot(E,2)&&z>=exact_iroot(E,4));U M0=E/2,L=lo_odd(z+1),H=M0-1;if(H%2==0)H--;Rank r;r.start(exact_iroot(E,2),7);M met,head;std::vector<uint8_t> clear((H-L)/2+1,1);U V=clear.size();head["initial_odd_radius_slots"]=V;
 // Physical p=M-r, x+=E-p. Exact bilateral head mask using both modular phases.
 for(U q:r.primes){if(q>z)break;if(q==2)continue;std::array<U,2> re={0,E%q};for(int side=0;side<2;side++){if(side&&re[1]==re[0]){head["coincident_head_rows"]++;continue;}U x=L+(re[side]+q-L%q)%q;if(x%2==0)x+=q;for(;x<=H;x+=2*q){head["bilateral_head_strike_attempts"]++;if(clear[(x-L)/2]){clear[(x-L)/2]=0;V--;head["fresh_bilateral_debits"]++;}}}}
 assert(V+head["fresh_bilateral_debits"]==clear.size());met["E"]=E;met["z"]=z;met["V"]=V;met["lower_L"]=L;met["lower_U"]=H;met["upper_L"]=E-H;met["upper_U"]=E-L;met["excluded_small_endpoint_odd_slots"]=(L-3)/2;met["diagonal_excluded"]=1;met["target_label_queries"]=0;met["theta"]=17;met["bin_size"]=4;
 std::map<U,U> bin_supply;const U k=4;int az=7;U W=r.periods[7],phiW=r.totients[7];
 auto select=[&](U idx){r.ops["goldbach_ordinal_periodic_reads"]++;return ((idx-1)/phiW)*W+r.units7[(idx-1)%phiW];};
 auto supply=[&](U bid){auto it=bin_supply.find(bid);if(it!=bin_supply.end()){r.ops["goldbach_supply_cache_hits"]++;return it->second;}U l=select(bid*k+1),h=select((bid+1)*k);assert(r.phi_periodic(h,az)-r.phi_periodic(l-1,az)==k);U n=h>17?r.group_supply(std::max<U>(l,18),h):0;assert(n<=k);bin_supply.emplace(bid,n);return n;};
 auto arm=[&](U l,U h,const std::string&name){U raw=0,own=0,both=0;U a=r.pi0[z],b=r.pi0[exact_iroot(h,2)],c=r.pi0[exact_iroot(h,3)];
  auto project=[&](U d,U gfloor){U gl=std::max(gfloor,ceildiv(l,d)),gh=h/d;if(gl>gh)return;r.ops["goldbach_denominator_projections"]++;std::vector<std::pair<U,U>> reflected;bool all_forbidden=false;for(U q:r.primes){if(q>z)break;if(q==2)continue;r.ops["goldbach_reflection_head_rows"]++;if(d%q==0){if(E%q==0)all_forbidden=true;continue;}U forb=(E%q)*inverse_prime(d,q,r.ops)%q;reflected.emplace_back(q,forb);}if(all_forbidden)return;
   U first=r.phi_periodic(gl-1,az),last=r.phi_periodic(gh,az);r.ops["goldbach_ordinal_periodic_reads"]+=2;if(first==last)return;
   for(U bid=first/k;bid<=(last-1)/k;bid++){r.ops["goldbach_bin_incidence_visits"]++;U all=0,o=0,m=0;
    for(U i=std::max(first+1,bid*k+1);i<=std::min(last,(bid+1)*k);i++){U g=select(i);assert(g>=gl&&g<=gh);r.ops["goldbach_rough_cofactor_slots_tested"]++;all++;bool aok=true,mok=true;for(auto [q,forb]:reflected){r.ops["goldbach_own_phase_tests"]++;if(g%q==0){aok=false;break;}r.ops["goldbach_reflected_phase_tests"]++;if(g%q==forb)mok=false;}if(aok){o++;if(mok)m++;}}
    U n=supply(bid);raw+=std::min(all,n);own+=std::min(o,n);both+=std::min(m,n);assert(m<=o&&o<=all);
   }
  };
  for(U i=a;i<b;i++){U p=r.primes[i];r.ops["goldbach_lpf_visits"]++;project(p,p);if(i<c){U end=r.pi0[exact_iroot(h/p,2)];for(U j=i;j<end;j++){r.ops["goldbach_middle_visits"]++;project(p*(U)r.primes[j],r.primes[j]);}}}
  assert(both<=own&&own<=raw);met[name+"_raw_cap"]=raw;met[name+"_own_head_cap"]=own;met[name+"_reflected_cap"]=both;return both;
 };
 U cm=arm(L,H,"minus"),cp=arm(E-H,E-L,"plus");met["overlap_credit_floor"]=0;met["certified_floor"]=V>cm+cp?V-cm-cp:0;met["without_reflection_floor"]=V>met["minus_own_head_cap"]+met["plus_own_head_cap"]?V-met["minus_own_head_cap"]-met["plus_own_head_cap"]:0;met["distinct_group_supplies"]=bin_supply.size();std::cout<<"{\"metrics\":";obj(met);std::cout<<",\"head\":";obj(head);std::cout<<",\"setup\":";obj(r.setup);std::cout<<",\"operations\":";obj(r.ops);std::cout<<"}\n";
}
int main(int argc,char**argv){if(argc==4&&std::string(argv[1])=="wave"){wave(std::stoull(argv[2]),std::stoull(argv[3]));return 0;}if(argc==4&&std::string(argv[1])=="goldbach"){goldbach(std::stoull(argv[2]),std::stoull(argv[3]));return 0;}if(argc!=8)return 2;centered(std::stoull(argv[1]),std::stoi(argv[2]),std::stoi(argv[3]),std::stoi(argv[4]),std::stoi(argv[5]),std::stoull(argv[6]),std::stoi(argv[7]));return 0;}
