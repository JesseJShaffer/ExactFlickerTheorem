// Round 7.6: source-only clipped quotient counts and bilateral head projection.
// Native bank + original ordinal group supply, no reads of target primality.
#define main r75_unused_main
#include "r75_carrier_generalized.inc"
#undef main
#include <limits>
#include <numeric>
#include <fstream>
static std::ofstream ledger;
static void put64(U v){for(int i=0;i<8;i++){ledger.put(static_cast<char>(v&255));v>>=8;}}

static U sub0(U a,U b){return a>=b?a-b:0;}
static U choose2(U a){return a<2?0:a*(a-1)/2;}
static U lastodd(U a){return a-(a%2==0);}
static U firstphase(U l,U mod,U phase){return l+(phase+mod-l%mod)%mod;}
static U oddphase(U l,U mod,U phase){U x=firstphase(l,mod,phase);return x+(x%2==0?mod:0);}
struct Fold {
 U W=1;std::vector<U> residues{0};std::vector<uint32_t> rank;std::vector<uint8_t> allowed;M ops;
 Fold(const Rank&bank,int depth,U E,bool bilateral){
  assert(depth>=1&&depth<=7);for(int i=0;i<depth;i++){
   U h=bank.primes[i];std::vector<U> next;U rE=E%h;
   for(U r:residues)for(U k=0;k<h;k++){U a=r+k*W;ops["prefix_lift_candidates"]++;ops["prefix_lift_phase_tests"]++;U t=a%h;if(t==0||(bilateral&&t==rE))continue;next.push_back(a);}
   W*=h;residues.swap(next);ops["prefix_promotions"]++;}
  std::sort(residues.begin(),residues.end(),[&](U a,U b){ops["prefix_sort_comparisons"]++;return a<b;});
  allowed.assign(W,0);rank.assign(W+1,0);ops["prefix_boolean_entries"]+=W;ops["prefix_rank_entries"]+=W+1;
  for(U r:residues){assert(r>0&&r<W);allowed[r]=1;ops["prefix_residue_writes"]++;}
  for(U r=1;r<W;r++){rank[r]=rank[r-1]+allowed[r];}rank[W]=rank[W-1];assert(rank[W]==residues.size());
 }
 U upto(U x)const{return (x/W)*residues.size()+rank[x%W];}
 U count(U l,U h)const{return l>h?0:upto(h)-upto(l-1);}
 U at(U i)const{assert(i&& !residues.empty());return ((i-1)/residues.size())*W+residues[(i-1)%residues.size()];}
 bool has(U x)const{return allowed[x%W];}
};
// Frozen period seed plus disjoint fresh head debits. The bitmap contains only
// <=z head roughness, never full target primality or tail composite labels.
struct HeadCarrier{
 U L,H,R,seed;std::vector<uint8_t> live;M ops;
 HeadCarrier(const Rank&bank,const Fold&f,int depth,U l,U h,U z,U E,bool bilateral,const Fold* quotient=nullptr):L(lo_odd(l)),H(lastodd(h)),R(0),seed(0){
  assert(L>z&&L<=H&&(!bilateral||E-H>z));live.assign((H-L)/2+1,0);ops["head_bitmap_entries"]=live.size();
  seed=f.count(L,H);ops["signed_period_rank_queries"]+=2;ops["complete_W_periods_in_clip"]=(H-L+1)/f.W;
  for(U a:f.residues){ops["seed_residue_clips"]++;for(U x=firstphase(L,f.W,a);x<=H;x+=f.W){assert(x%2);live[(x-L)/2]=1;R++;ops["seed_materialized_slots"]++;}}
  assert(R==seed);
  std::map<U,std::vector<U>> quotient_lanes;
  for(U i=depth;i<bank.primes.size();i++){
   U hq=bank.primes[i];if(hq>z)break;ops["promoted_head_sources"]++;U rE=E%hq;
   U old=R,debit=0;for(int side=0;side<(bilateral?2:1);side++){if(side&&rE==0){ops["coincident_head_phases"]++;continue;}U a=side?rE:0;ops["head_phase_clips"]++;
    auto strike=[&](U x){ops["head_strike_attempts"]++;auto &v=live[(x-L)/2];if(v){v=0;R--;debit++;ops["fresh_head_debits"]++;}};
    if(!quotient){for(U x=oddphase(L,hq,a);x<=H;x+=2*hq)strike(x);}
    else{assert(bilateral&&depth>=5);U w=quotient->W,key=hq%w;auto it=quotient_lanes.find(key);
      if(it==quotient_lanes.end()){std::vector<U> lanes;for(U g=1;g<w;g+=2){ops["quotient_lane_build_phase_tests"]++;if(quotient->has(key*g))lanes.push_back(g);}ops["quotient_lane_table_entries"]+=lanes.size();it=quotient_lanes.emplace(key,std::move(lanes)).first;}else ops["quotient_lane_cache_hits"]++;
      U lo=ceildiv(side?E-H:L,hq),hi=(side?E-L:H)/hq;if(lo<=hi)for(U r:it->second){ops["quotient_residue_clips"]++;for(U g=firstphase(lo,w,r);g<=hi;g+=w){ops["quotient_candidate_placements"]++;U y=hq*g;ops["full_wheel_phase_tests"]++;if(f.has(y))strike(side?E-y:y);}}}
    }
   assert(old==R+debit);ops["promotion_balance_checks"]++;
  }
  assert(seed==R+ops["fresh_head_debits"]);
 }
 bool has(U x)const{assert(x>=L&&x<=H&&x%2);return live[(x-L)/2]!=0;}
};
static U nextp(const Rank&r,U z){for(U p:r.primes)if(p>z)return p;assert(false);return 0;}
static U primeinv(U a,U q,M&ops){return inverse_prime(a,q,ops);}
struct Hit{U x,idx;};
static bool byhit(const Hit&a,const Hit&b){return a.x<b.x||(a.x==b.x&&a.idx<b.idx);}
static U source_row(const HeadCarrier&C,U E,U p,bool plus,U l,U h,std::vector<Hit>&v,U idx,M&ops){
 if(l>h){return 0;}U a=oddphase(l,p,plus?E%p:0),n=0;ops["source_quotient_clips"]++;
 for(U x=a;x<=h;x+=2*p){ops["source_progression_slots"]++;ops["head_bitmap_reads"]++;if(C.has(x)){v.push_back({x,idx});n++;ops["source_incidence_writes"]++;}}
 return n;
}
// Original R751 four-lane M3 projection, with shared bilateral head mask
// instead of repeating each head row on each cofactor. Matched old inner loop
// evaluated only at the 10M/z251 control; its tests are recorded separately.
static std::pair<U,U> ordinal_m3(Rank&r,const HeadCarrier&C,U E,U z,M&ops,bool matched){
 const U W=r.periods[7],phi=r.totients[7],k=4;
 std::map<U,std::array<uint8_t,210>> small;
 std::map<std::pair<U,U>,uint8_t> masks;std::map<U,U> supplies;
 auto sparse_mask=[&](U d,U bid){U dk=d%210,bk=bid%(phi/k);auto key=std::make_pair(dk,bk);auto it=masks.find(key);if(it!=masks.end()){ops["sparse_bin_mask_cache_hits"]++;return it->second;}auto jt=small.find(dk);
  if(jt==small.end()){std::array<uint8_t,210> mask{};for(U g=1;g<210;g++){bool ok=true;for(int j=1;j<4;j++){U q=r.primes[j];ops["small_phase_build_tests"]++;if((dk%q)*(g%q)%q==E%q){ok=false;break;}}mask[g]=ok;ops["small_phase_table_entries"]++;}jt=small.emplace(dk,mask).first;}
  uint8_t out=0;for(U i=0;i<k;i++){ops["sparse_bin_phase_reads"]++;if(jt->second[r.units7[bk*k+i]%210])out|=uint8_t(1U<<i);}masks.emplace(key,out);return out;};
 auto select=[&](U i){ops["own_ordinal_select"]++;return ((i-1)/phi)*W+r.units7[(i-1)%phi];};
 auto supply=[&](U bid){auto it=supplies.find(bid);if(it!=supplies.end()){ops["supply_cache_hits"]++;return it->second;}U l=select(bid*k+1),h=select((bid+1)*k);U n=r.group_supply(std::max<U>(18,l),h);assert(n<=k);supplies[bid]=n;return n;};
 auto arm=[&](bool plus){U l=plus?E-C.H:C.L,h=plus?E-C.L:C.H,cap=0;
  auto project=[&](U d,U gf){U gl=std::max(gf,ceildiv(l,d)),gh=h/d;if(gl>gh)return;ops["denominator_projections"]++;U f=r.phi_periodic(gl-1,7),e=r.phi_periodic(gh,7);ops["own_period_rank"]+=2;if(f==e)return;
   for(U bid=f/k;bid<=(e-1)/k;bid++){ops["bin_visits"]++;uint8_t mask=sparse_mask(d,bid);U a=std::max(f+1,bid*k+1),b=std::min(e,(bid+1)*k),ncand=0,good=0;
    for(U i=a;i<=b;i++){ops["sparse_clip_lane_tests"]++;if(!(mask&(1U<<(i-bid*k-1))))continue;ncand++;U g=select(i),y=d*g,x=plus?E-y:y;ops["coupled_product_placements"]++;ops["shared_head_bitmap_reads"]++;bool ok=C.has(x);good+=ok;
     if(matched){bool old=true;for(U q:r.primes){if(q<=7)continue;if(q>z)break;ops["matched_R751_remaining_head_tests"]++;if(g%q==0||(d%q)*(g%q)%q==E%q){old=false;break;}}assert(old==ok);ops["matched_cofactor_checks"]++;}
    }
    ops["coupled_candidate_slots"]+=ncand;if(ncand)cap+=std::min(supply(bid),good);
   }
  };
  U a=r.pi0[z],b=r.pi0[exact_iroot(h,2)],c=r.pi0[exact_iroot(h,3)];for(U i=a;i<b;i++){U q=r.primes[i];ops["lpf_visits"]++;project(q,q);if(i<c){U end=r.pi0[exact_iroot(h/q,2)];for(U j=i;j<end;j++){ops["middle_visits"]++;project(q*(U)r.primes[j],r.primes[j]);}}}return cap;
 };
 U cm=arm(false),cp=arm(true);ops["distinct_group_supplies"]=supplies.size();ops["sparse_bin_mask_entries"]=masks.size();ops["remaining_head_tests_after"]=0;
 return {cm,cp};
}
static void gold(U E,U z){
 assert(E%2==0&&z>=17);Rank r;r.start(exact_iroot(E,2),7);U p0=nextp(r,z);assert(U128(p0)*p0*p0*p0>E);
 U L=lo_odd(z+1),H=lastodd(E/2-1);Fold w4(r,4,E,true),w5(r,5,E,true),w6(r,6,E,true),w7(r,7,E,true);HeadCarrier C(r,w7,7,L,H,z,E,true,&w5);
 M met,po,go,mo,source;auto ac=ordinal_m3(r,C,E,z,mo,E==10000000&&z==251);
 U cm=ac.first,cp=ac.second;std::vector<U> ps,qs;
 for(U p:r.primes)if(p>z&&p*p<=H)ps.push_back(p);
 for(U q:r.primes)if(q>z&&q*q<=E-L)qs.push_back(q);
 std::vector<uint8_t> pairs(C.live.size(),0);po["pair_incidence_bitmap_entries"]=pairs.size();U pair_sum=0,diag=0,nonempty=0,full6=0,full7=0,raw6=0,raw7=0;
 // Exhaustive ordered source pairs. CRT on x=p*k and E-x=q*l,
 // quotient clipping and periodic W6/W7 masks; no target primality.
 for(U p:ps)for(U q:qs){po["ordered_source_pairs"]++;U l=std::max(L,p*p),h=std::min(H,E-q*q);if(l>h){po["empty_square_onset_clips"]++;continue;}U mod,res;
  if(p==q){po["diagonal_pairs"]++;if(E%p){po["diagonal_incompatible"]++;continue;}mod=p;res=0;}
  else{mod=p*q;res=p*((E%q)*primeinv(p,q,po)%q);}
  U a=oddphase(l,mod,res);po["signed_quotient_clips"]++;if(a>h){po["empty_quotient_clips"]++;continue;}U n=(h-a)/(2*mod)+1;full6+=n/(w6.W/2);full7+=n/(w7.W/2);U n6=0,n7=0,good=0;
  for(U x=a;x<=h;x+=2*mod){po["paired_quotient_slots"]++;assert(x%p==0&&(E-x)%q==0);bool b6=w6.has(x),b7=w7.has(x);po["W6_phase_reads"]++;po["W7_phase_reads"]++;n6+=b6;n7+=b7;assert(!b7||b6);if(!b7)continue;po["shared_head_bitmap_reads"]++;if(!C.has(x))continue;auto &v=pairs[(x-L)/2];assert(v<255);v++;good++;po["pair_incidence_writes"]++;}
  raw6+=n6;raw7+=n7;pair_sum+=good;nonempty+=good>0;if(p==q)diag+=good;
 }
 // Separate non-Cartesian grouped supplier. Rank blocks are fixed before any
 // source hits are observed. Source progressions are aggregated via sorted
 // sparse incidence lists; canonical least proper source gives disjoint blocks.
 const U G=16;std::vector<Hit> a,b;
 for(U i=0;i<ps.size();i++){go["minus_source_rows"]++;source_row(C,E,ps[i],false,std::max(L,ps[i]*ps[i]),H,a,i,go);}
 for(U i=0;i<qs.size();i++){go["plus_source_rows"]++;source_row(C,E,qs[i],true,L,std::min(H,E-qs[i]*qs[i]),b,i,go);}
 auto sortHits=[&](std::vector<Hit>&v){std::sort(v.begin(),v.end(),[&](const Hit&x,const Hit&y){go["source_sort_comparisons"]++;return byhit(x,y);});};sortHits(a);sortHits(b);
 U i=0,j=0,uniona=0,unionb=0,overlap=0,D=0,sameleft=0,sameright=0,bothchange=0,groupraw=0,maxa=0,maxb=0,groupdiag=0;
 std::map<std::pair<U,U>,U> groupmass,ownermass;
 // Read sparse source incidences in physical order. No Cartesian pair loop
 // over the full bank, only the <=9 occupied incidences per common address.
 while(i<a.size()||j<b.size()){
  U x=std::min(i<a.size()?a[i].x:UINT64_MAX,j<b.size()?b[j].x:UINT64_MAX),ii=i,jj=j;go["sparse_address_groups"]++;
  while(i<a.size()&&a[i].x==x){i++;go["merged_source_incidence_reads"]++;}while(j<b.size()&&b[j].x==x){j++;go["merged_source_incidence_reads"]++;}
  U m=i-ii,n=j-jj;maxa=std::max(maxa,m);maxb=std::max(maxb,n);uniona+=m>0;unionb+=n>0;assert(m<=3&&n<=3);put64(x);put64(m);put64(n);go["ledger_bytes"]+=24;
  U k=m*n;assert(pairs[(x-L)/2]==k);go["per_address_pair_multiplicity_checks"]++;if(!k)continue;
  overlap++;groupraw+=k;D+=choose2(k);sameleft+=m*choose2(n);sameright+=n*choose2(m);bothchange+=2*choose2(m)*choose2(n);
  ownermass[{a[ii].idx/G,b[jj].idx/G}]++;go["disjoint_owner_block_increments"]++;
  for(U s=ii;s<i;s++)for(U t=jj;t<j;t++){groupmass[{a[s].idx/G,b[t].idx/G}]++;go["occupied_pair_group_increments"]++;groupdiag+=ps[a[s].idx]==qs[b[t].idx];}
 }
 assert(groupraw==pair_sum&&groupdiag==diag&&D==sameleft+sameright+bothchange);U allpositive=0,blockcredit=0,blockpairs=0;
 // A genuinely block-level (but deliberately conservative) sufficient test:
 // S_B>(#pairs-1)*U_B, with uniform pair upper capacity from signed clips.
 // Overlapping prime ranges permit a diagonal; use the weaker diagonal stride.
 for(auto &[key,mass]:groupmass){U p=key.first*G,q=key.second*G,pe=std::min<U>(p+G,ps.size()),qe=std::min<U>(q+G,qs.size());U k=(pe-p)*(qe-q);bool overlapRange=ps[p]<=qs[qe-1]&&qs[q]<=ps[pe-1];U stride=overlapRange?2*std::min(ps[p],qs[q]):2*ps[p]*qs[q];U ub=(H-L)/stride+1;go["uniform_block_upper_tests"]++;assert(mass<=k*ub);if(mass>(k-1)*ub){allpositive++;blockpairs+=k;blockcredit+=k;}}
 U owner=0;for(auto &[key,v]:ownermass){(void)key;owner+=v;}assert(owner==overlap&&overlap<=std::min(uniona,unionb)&&uniona<=cm&&unionb<=cp);
 bool semi=U128(p0)*p0*p0>E;assert(!semi||(D==0&&overlap==pair_sum&&maxa<=1&&maxb<=1));U credit=sub0(pair_sum,D);assert(credit<=overlap);U floor=sub0(C.R+credit,cm+cp),ownerfloor=sub0(C.R+owner,cm+cp);
 met={{"E",E},{"z",z},{"lower_L",L},{"lower_U",H},{"p0",p0},{"p0_cube",p0*p0*p0},{"semiprime_regime",semi},{"V",C.R},{"minus_cap",cm},{"plus_cap",cp},{"minus_source_union",uniona},{"plus_source_union",unionb},{"minus_raw_hits",a.size()},{"plus_raw_hits",b.size()},{"minus_max_proper_sources",maxa},{"plus_max_proper_sources",maxb},{"pair_sum",pair_sum},{"nonempty_source_pairs",nonempty},{"diagonal_credit",diag},{"D3_ub",D},{"D_same_left",sameleft},{"D_same_right",sameright},{"D_both_change",bothchange},{"credit_min",credit},{"grouped_exact_credit",owner},{"grouped_exact_floor",ownerfloor},{"zero_credit_floor",sub0(C.R,cm+cp)},{"floor",floor},{"W6_bilateral_units",w6.residues.size()},{"W7_bilateral_units",w7.residues.size()},{"W6_prefix_hits",raw6},{"W7_prefix_hits",raw7},{"W6_complete_progression_cycles",full6},{"W7_complete_progression_cycles",full7},{"source_minus_count",ps.size()},{"source_plus_count",qs.size()},{"group_size",G},{"total_group_blocks",ceildiv(ps.size(),G)*ceildiv(qs.size(),G)},{"occupied_group_blocks",groupmass.size()},{"disjoint_owner_group_blocks",ownermass.size()},{"uniform_all_positive_blocks",allpositive},{"uniform_block_pairs",blockpairs},{"uniform_block_credit",blockcredit},{"target_label_queries",0}};
 // Strictly matched W6 head construction at the central M3 control.
 M w6head,w7dense,w7w4;if(E==10000000&&z==251){HeadCarrier C6(r,w6,6,L,H,z,E,true),C7(r,w7,7,L,H,z,E,true),C4(r,w7,7,L,H,z,E,true,&w4);assert(C6.live==C.live&&C7.live==C.live&&C4.live==C.live);w6head=C6.ops;w7dense=C7.ops;w7w4=C4.ops;}
 std::cout<<"{\"metrics\":";obj(met);std::cout<<",\"paired_operations\":";obj(po);std::cout<<",\"grouped_operations\":";obj(go);std::cout<<",\"ordinal_operations\":";obj(mo);std::cout<<",\"group_supply_operations\":";obj(r.ops);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<",\"W4_setup\":";obj(w4.ops);std::cout<<",\"W5_setup\":";obj(w5.ops);std::cout<<",\"W6_setup\":";obj(w6.ops);std::cout<<",\"W7_setup\":";obj(w7.ops);std::cout<<",\"W7_head_operations\":";obj(C.ops);std::cout<<",\"matched_W6_head_operations\":";obj(w6head);std::cout<<",\"matched_W7_dense_head_operations\":";obj(w7dense);std::cout<<",\"matched_W7_W4_quotient_head_operations\":";obj(w7w4);std::cout<<"}\n";
}
// Wide-shell raw proper divisor counts from clipped cofactor intervals. This
// retains R751's no destination-product raw supplier. Wheel depth changes
// only the periodic prefix, not the carrier or head cutoff.
static U rough_count(const Rank&r,const Fold&w,int depth,U z,U l,U h,M&ops,std::vector<uint32_t>* occupancy=nullptr){if(l>h)return 0;ops["cofactor_interval_queries"]++;U f=w.upto(l-1),e=w.upto(h);ops["period_rank_reads"]+=2;U n=0,tests=0;
 for(U i=f+1;i<=e;i++){U g=w.at(i);ops["period_select_reads"]++;bool ok=true;for(U j=depth;j<r.primes.size();j++){U p=r.primes[j];if(p>z)break;tests++;if(g%p==0){ok=false;break;}}n+=ok;if(ok&&occupancy){(*occupancy)[g%w.W]++;ops["occupied_residue_increments"]++;}}
 ops["remaining_cofactor_head_tests"]+=tests;return n;
}
static void wide(U N,int depth,bool harvest){U L=N*N+1,H=N*N+2*N,z=4*exact_iroot(N,2)+1,b=exact_iroot(N*N*N,4);Rank r;r.start(N,depth);U p0=nextp(r,z);assert(U128(p0)*p0*p0*p0>H&&U128(p0)*(b+1)*(b+1)>H);Fold w(r,depth,0,false);M ops,met;
 std::vector<uint32_t> occupancy(w.W,0);ops["occupancy_table_entries"]=w.W;U R=rough_count(r,w,depth,z,L,H,ops,&occupancy),raw=0,low=0,high=0;U occupied=0,reused=0,maxocc=0;for(U v:occupancy){ops["occupancy_table_scan"]++;occupied+=v>0;reused+=v>1;maxocc=std::max(maxocc,v);}std::vector<U> qs;
 for(U q:r.primes)if(q>z){qs.push_back(q);ops["raw_divisor_source_rows"]++;U n=rough_count(r,w,depth,z,ceildiv(L,q),H/q,ops);raw+=n;if(q<=b)low+=n;else high+=n;}
 U D=0,star=0,ll=0,lh=0,starll=0,starlh=0,triple=0,allhits=0;M hop;
 if(harvest){
  // Every q<=N and p<=N has pq<=N^2<L, so a third head-rough
  // factor >=p0 is required. This exact clip bounds the pair search.
  // Pair witnesses are generated from quotient intervals, not raw hit labels.
  std::vector<std::tuple<U,U,U>> hit;
  for(U i=0;i<qs.size();i++){U p=qs[i];if(U128(p)*p*p0>H)break;hop["first_source_rows"]++;U qmax=std::min(N,H/(p*p0));
   for(U j=i+1;j<qs.size()&&qs[j]<=qmax;j++){U q=qs[j];hop["paired_source_clips"]++;U den=p*q,l=ceildiv(L,den),h=H/den;if(l>h)continue;hop["nonempty_pair_quotient_clips"]++;assert(q>b? p<=b:true);U f=w.upto(l-1),e=w.upto(h);hop["pair_period_rank_reads"]+=2;
    for(U k=f+1;k<=e;k++){U g=w.at(k);hop["pair_cofactor_slots"]++;bool ok=true;for(U s=depth;s<r.primes.size();s++){U hq=r.primes[s];if(hq>z)break;hop["pair_remaining_head_tests"]++;if(g%hq==0){ok=false;break;}}if(ok){assert(g>=p0);U x=den*g;hit.emplace_back(x,p,q);hop["source_constructed_pair_witnesses"]++;}}
   }
  }
  std::sort(hit.begin(),hit.end(),[&](const auto&a,const auto&c){hop["witness_sort_comparisons"]++;return a<c;});allhits=hit.size();
  for(U i=0;i<hit.size();){U j=i+1,x=std::get<0>(hit[i]),p=std::get<1>(hit[i]),q=std::get<2>(hit[i]);while(j<hit.size()&&std::get<0>(hit[j])==x)j++;
   U k=j-i;assert(k==1||k==3);put64(x);put64(k==1?2:3);hop["ledger_bytes"]+=16;D++;if(q<=b)ll++;else lh++;
   // Canonical least-source star debits (x,other) are disjoint. k=3
   // represents three distinct proper sources, hence two payable debits.
   U s=0;for(U t=i;t<j;t++)if(std::get<1>(hit[t])==p){s++;if(std::get<2>(hit[t])<=b)starll++;else starlh++;}assert(s==(k==1?1:2));star+=s;triple+=k==3;hop["canonical_destination_groups"]++;i=j;
  }
 }
 assert(raw>=star&&star==D+triple&&star==starll+starlh&&D==ll+lh);U floor=sub0(R,raw),pairfloor=sub0(R+ D,raw),starfloor=sub0(R+star,raw);
 // U-L is the physical diameter; width is U-L+1 = 2N.
 met={{"N",N},{"L",L},{"U",H},{"z",z},{"p0",p0},{"curved_floor",b},{"W",w.W},{"depth",(U)depth},{"physical_width",H-L+1},{"occupied_residue_count",occupied},{"reused_residue_count",reused},{"excess_addresses_over_residues",R-occupied},{"maximum_residue_occupancy",maxocc},{"strict_non_aliasing",w.W<H-L},{"R",R},{"raw_divisor_hits",raw},{"raw_subcurved_hits",low},{"raw_curved_hits",high},{"no_credit_floor",floor},{"D_min_disjoint_destination_pairs",D},{"D_min_low_low",ll},{"D_min_low_high",lh},{"star_debit_credit",star},{"star_low_low",starll},{"star_low_high",starlh},{"three_distinct_proper_sources",triple},{"pair_witness_count",allhits},{"floor_with_D_min",pairfloor},{"floor_with_star",starfloor},{"harvest_enabled",harvest},{"target_label_queries",0}};
 std::cout<<"{\"metrics\":";obj(met);std::cout<<",\"operations\":";obj(ops);std::cout<<",\"harvest_operations\":";obj(hop);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<",\"wheel_setup\":";obj(w.ops);std::cout<<"}\n";
}
int main(int argc,char**argv){assert(argc>=5);ledger.open(argv[argc-1],std::ios::binary);assert(ledger);std::string m=argv[1];U n=std::stoull(argv[2]);if(m=="gold"){assert(argc==5);gold(n,std::stoull(argv[3]));}else if(m=="wide"){assert(argc==6);wide(n,std::stoi(argv[3]),std::stoi(argv[4])!=0);}else return 2;ledger.close();assert(ledger);return 0;}
