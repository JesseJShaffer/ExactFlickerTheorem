// R78: source-only signed rank cancellation; inherited square bank and wheel.
#include "r76_helpers.inc"
#include <cstdint>
#include <climits>

// Aggregate empty rank plateaux and count only canonical LPF cofactors.
// For q^2<=x=q*u, excluding all primes h<q through sqrt(upper_u)
// suffices: any forbidden factor has a least prime factor <=sqrt(u),
// unless u itself is prime, in which case u>=q rules out a smaller factor.
static void wide78(U N,int depth){
 assert(N>=10000&&N<=10000000&&depth>=4&&depth<=7);
 U L=N*N+1,H=N*N+2*N,z=4*exact_iroot(N,2)+1;
 Rank r;r.start(N,7);Fold physical(r,7,0,false);Fold quotient(r,depth,0,false);
 HeadCarrier R(r,physical,7,L,H,z,0,false);
 U b=exact_iroot(U(N)*N,2); // N itself; curved threshold computed safely below.
 U blo=0,bhi=b+1;U128 t=U128(N)*N*N;
 while(bhi-blo>1){U mid=(blo+bhi)/2;if(U128(mid)*mid*mid*mid<=t)blo=mid;else bhi=mid;}
 b=blo;
 std::vector<U> cuts;for(U c=31;c<=N;c=c*2+1)if(c>=r.primes[depth-1])cuts.push_back(c);
 std::vector<U> first_reject(cuts.size()+1,0);
 U first=r.pi0[z],end=r.primes.size(),C=0,high=0,prefix=0;
 U slabs=0,zeroSlabs=0,zeroRows=0,nonzeroSlabs=0,multiZero=0,multiPositive=0,rankReads=0,selectReads=0,divs=0,comparisons=0,rootQueries=0;
 U phaseTests=0,cofactors=0,singleSupport=0,positiveOwners=0,oldCapRows=0,rowsReduced=0,headHorizonReduction=0,cutComps=0,nonleastRejected=0,headRejected=0;
 U fullCycles=0,maxClip=0,rows=0,earlyExact=0,canonicalTailPrimeCofactor=0;
 for(U i=first;i<end;){
  U q=r.primes[i],lo=(L-1)/q,hi=H/q;divs+=2;U a=quotient.upto(lo),c=quotient.upto(hi);rankReads+=2;++slabs;
  // F(lo),F(hi) are both nonincreasing with q. Their current last units
  // give the largest q' guaranteed to preserve BOTH endpoint ranks.
  U limit=N;
  if(a){limit=std::min(limit,(L-1)/quotient.at(a));++selectReads;++divs;}
  if(c){limit=std::min(limit,H/quotient.at(c));++selectReads;++divs;}
  U j=std::upper_bound(r.primes.begin()+i,r.primes.end(),limit,[&](U x,U y){++comparisons;return x<y;})-r.primes.begin();
  assert(j>i);U len=j-i;rows+=len;
  if(a==c){++zeroSlabs;zeroRows+=len;multiZero+=len>1;i=j;continue;}
  ++nonzeroSlabs;multiPositive+=len>1;
  // No positive common-rank slab can contain two distinct odd sources:
  // their common u>N would give destination separation >=2u>2N.
  assert(len==1&&hi>=q&&lo+1>=q);
  prefix+=c-a;cofactors+=c-a;singleSupport+=c-a==1;
  fullCycles+=(hi-lo)/quotient.W;maxClip=std::max(maxClip,hi-lo);
  U hmax=std::min(q-1,exact_iroot(hi,2));++rootQueries;
  U cap=r.pi0[hmax];oldCapRows+=i-depth;rowsReduced+=i-cap;headHorizonReduction+=hmax<z;
  U own=0;
  for(U k=a+1;k<=c;++k){
   U u=quotient.at(k);++selectReads;U factor=0;
   for(U s=depth;s<cap;++s){++phaseTests;U h=r.primes[s];if(u%h==0){factor=h;break;}}
   if(!factor){++own;first_reject.back()++;}
   else {headRejected+=factor<=z;nonleastRejected+=factor>z;U at=std::lower_bound(cuts.begin(),cuts.end(),factor,[&](U x,U y){++cutComps;return x<y;})-cuts.begin();first_reject[at]++;}
  }
  C+=own;positiveOwners+=own>0;high+=(q>b?own:0);if(hmax<=z)canonicalTailPrimeCofactor+=own;
  earlyExact+=hmax<=r.primes[depth-1];i=j;
 }
 assert(rows==end-first&&R.R>=C&&multiPositive==0);
 // For each fixed threshold c, any not-yet-rejected cofactor is a safe
 // upper capacity. If the square horizon was reached first, it is exact.
 U pending=prefix;std::vector<U> caps;for(U n:first_reject){pending-=n;caps.push_back(pending);}assert(pending==0&&caps[cuts.size()-1]==C);
 M m={{"N",N},{"L",L},{"U",H},{"z",z},{"R",R.R},{"C",C},{"floor",R.R-C},{"curved_LPF_owned",high},{"physical_W",physical.W},{"quotient_W",quotient.W},{"prefix_only_cap",prefix},{"prefix_only_floor",sub0(R.R,prefix)},{"target_label_queries",0},{"tail_destination_products_materialized",0},{"separate_raw_or_debit_supplier_calls",0}};
 M o={{"tail_source_labels_covered",rows},{"rank_slabs",slabs},{"zero_slabs",zeroSlabs},{"zero_source_labels_retired",zeroRows},{"multi_source_zero_slabs",multiZero},{"positive_slabs",nonzeroSlabs},{"positive_multi_source_slabs",multiPositive},{"source_rank_reads",rankReads},{"cofactor_select_reads",selectReads},{"rank_plateau_divisions",divs},{"rank_plateau_binary_search_comparisons",comparisons},{"square_root_queries",rootQueries},{"remaining_cofactor_phase_tests",phaseTests},{"cofactor_candidates",cofactors},{"support_one_positive_slabs",singleSupport},{"positive_owner_rows",positiveOwners},{"owner_cutoff_rows_before_horizon_cap",oldCapRows},{"owner_cutoff_rows_eliminated_by_horizon",rowsReduced},{"horizon_below_head_rows",headHorizonReduction},{"cutoff_bucket_comparisons",cutComps},{"head_rejected_prefix_candidates",headRejected},{"nonleast_rejected_prefix_candidates",nonleastRejected},{"complete_quotient_periods",fullCycles},{"max_nonempty_quotient_clip",maxClip},{"exact_by_prefix_rows",earlyExact},{"owner_hits_with_horizon_below_head",canonicalTailPrimeCofactor}};
 std::cout<<"{\"metrics\":";obj(m);std::cout<<",\"owner_operations\":";obj(o);std::cout<<",\"physical_head_operations\":";obj(R.ops);std::cout<<",\"physical_wheel_setup\":";obj(physical.ops);std::cout<<",\"quotient_wheel_setup\":";obj(quotient.ops);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<",\"threshold_bounds\":[";
 for(U i=0;i<cuts.size();++i){if(i)std::cout<<',';obj({{"cutoff",cuts[i]},{"cap",caps[i]},{"floor",sub0(R.R,caps[i])}});}std::cout<<"]}\n";
}

// Exact quotient mask with clipped phase exclusion. All bits are quotient
// indices, not target primality labels. Counters do not omit dead-row checks.
struct PhaseTables{
 std::vector<std::vector<uint32_t>> inv; U entries=0,steps=0;
 explicit PhaseTables(const Rank&r){inv.resize(r.primes.size());for(U i=1;i<r.primes.size();++i){U h=r.primes[i];inv[i].resize(h);entries+=h;inv[i][1]=1;for(U j=2;j<h;++j){inv[i][j]=h-(h/j)*inv[i][h%j]%h;++steps;}}}
};
struct ClipOps{U masks=0,slots=0,words=0,rows=0,head=0,own=0,cross=0,clipped_empty=0,constant=0,inverse=0,strikes=0,fresh=0,early=0,zero_phase=0,clip_divs=0,card_reads=0,singletons=0,positive_one=0;M data()const{return {{"quotient_masks",masks},{"quotient_slots_encoded",slots},{"quotient_words_initialized",words},{"phase_rows",rows},{"head_phase_rows",head},{"earlier_own_phase_rows",own},{"cross_arm_phase_rows",cross},{"empty_onset_rows",clipped_empty},{"constant_phase_rows",constant},{"inverse_reads",inverse},{"quotient_bit_strike_attempts",strikes},{"fresh_quotient_debits",fresh},{"early_empty_masks",early},{"phase_rows_with_no_slots",zero_phase},{"onset_clip_divisions",clip_divs},{"cardinality_reads",card_reads},{"support_one_input_masks",singletons},{"support_one_positive_masks",positive_one}};}};
struct ClipMask{
 U A,D,n,live;std::vector<U> v;ClipOps&o;
 ClipMask(U a,U d,U nn,ClipOps&op):A(a),D(d),n(nn),live(nn),v((nn+63)/64,~U(0)),o(op){++o.masks;o.slots+=n;o.words+=v.size();o.singletons+=n==1;if(n%64)v.back()=(U(1)<<(n%64))-1;}
 U count(){++o.card_reads;return live;}
 void exclude(const PhaseTables&T,U i,U h,U phase,U start,int type){
  ++o.rows;if(type==0)++o.head;else if(type==1)++o.own;else ++o.cross;
  if(start>=n){++o.clipped_empty;return;}
  U a=A%h,d=D%h,t=(phase%h+h-a)%h,step=h,j;
  if(!d){++o.constant;if(t){++o.zero_phase;return;}j=start;step=1;}
  else{U res=t*T.inv[i][d]%h;++o.inverse;j=start+(res+h-start%h)%h;}
  if(j>=n){++o.zero_phase;return;}
  for(;j<n;j+=step){++o.strikes;U &w=v[j/64],b=U(1)<<(j%64);if(w&b){w&=~b;--live;++o.fresh;}}
 }
};
static U make_clip(U l,U h,U q,U res,U &a){if(l>h)return 0;a=oddphase(l,q,res);return a>h?0:(h-a)/(2*q)+1;}
static void gold78(U E,U z){
 assert(E%2==0&&E>=518400&&E<=100000000&&z>=17);
 Rank r;r.start(exact_iroot(E,2),7);PhaseTables T(r);Fold W(r,7,E,true);
 U L=lo_odd(z+1),H=lastodd(E/2-1);HeadCarrier R(r,W,7,L,H,z,E,true);
 U first=r.pi0[z],pEnd=r.pi0[exact_iroot(H,2)],qEnd=r.pi0[exact_iroot(E-L,2)];
 ClipOps o;U cm=0,cp=0,plusOnly=0,rm=0,rp=0,partial=0,rows=0,nonemptyBlocks=0,maxblock=0;const U G=16;
 std::vector<U> minusBlocks(ceildiv(pEnd-first,G)),plusBlocks(ceildiv(qEnd-first,G)),exclusiveBlocks(plusBlocks.size()),credit32Blocks(plusBlocks.size());
 auto clearHead=[&](ClipMask&m){for(U i=1;i<first&&m.live;++i){U h=r.primes[i];m.exclude(T,i,h,0,0,0);if(E%h&&m.live)m.exclude(T,i,h,E%h,0,0);}if(!m.live)++o.early;};
 for(int side=0;side<2;++side){U end=side?qEnd:pEnd;
  for(U i=first;i<end;++i){++rows;U q=r.primes[i],a=0;
   U n=make_clip(side?L:std::max(L,q*q),side?std::min(H,E-q*q):H,q,side?E%q:0,a);if(!n)continue;
   ClipMask m(a,2*q,n,o);clearHead(m);U raw=m.count();if(side)rp+=raw;else rm+=raw;
   for(U j=first;j<i&&m.live;++j){U h=r.primes[j];m.exclude(T,j,h,side?E%h:0,0,1);}
   U own=m.count();o.positive_one+=own==1;
   U b=(i-first)/G;
   if(!side){cm+=own;minusBlocks[b]+=own;continue;}
   cp+=own;plusBlocks[b]+=own;
   // First obstruction order: all lower-arm owners first, then upper-arm
   // owners. Earlier LOWER rows need their own square-onset clip.
   U after32=own;
   for(U j=first;j<pEnd&&m.live;++j){U h=r.primes[j],start=0;if(h*h>a){start=ceildiv(h*h-a,2*q);++o.clip_divs;}m.exclude(T,j,h,0,start,2);if(j-first<32)after32=m.count();}
   U exclusive=m.count();plusOnly+=exclusive;exclusiveBlocks[b]+=exclusive;partial+=own-after32;credit32Blocks[b]+=own-after32;
  }
 }
 assert(cp>=plusOnly&&R.R>=cm+plusOnly);U overlap=cp-plusOnly;
 for(U i=0;i<plusBlocks.size();++i){assert(plusBlocks[i]>=exclusiveBlocks[i]);U credit=plusBlocks[i]-exclusiveBlocks[i];nonemptyBlocks+=credit>0;maxblock=std::max(maxblock,credit);assert(credit>=credit32Blocks[i]);}
 M m={{"E",E},{"z",z},{"V",R.R},{"minus_raw",rm},{"plus_raw",rp},{"minus_owner_union",cm},{"plus_owner_union",cp},{"plus_exclusive",plusOnly},{"canonical_overlap",overlap},{"overlap_from_first_32_lower_rows",partial},{"floor",R.R-cm-plusOnly},{"partial_floor",sub0(R.R+partial,cm+cp)},{"target_label_queries",0},{"tail_destination_products_materialized",0},{"separate_CRT_pair_progressions",0},{"source_rows",rows},{"positive_credit_blocks",nonemptyBlocks},{"max_credit_block",maxblock},{"block_size",G}};
 std::cout<<"{\"metrics\":";obj(m);std::cout<<",\"quotient_operations\":";obj(o.data());std::cout<<",\"head_operations\":";obj(R.ops);std::cout<<",\"wheel_setup\":";obj(W.ops);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<",\"inverse_setup\":";obj({{"entries",T.entries},{"recurrence_steps",T.steps}});std::cout<<",\"upper_blocks\":[";
 for(U i=0;i<plusBlocks.size();++i){if(i)std::cout<<',';obj({{"owner_mass",plusBlocks[i]},{"exclusive_mass",exclusiveBlocks[i]},{"credit32",credit32Blocks[i]},{"overlap",plusBlocks[i]-exclusiveBlocks[i]}});}std::cout<<"]}\n";
}

// Discrepancy on an actual complete prefix period, with square-onset
// activation assumed before the period starts. Only selected rows, not
// full prime status. Retain both arms on the same physical phase.
struct Osc{int64_t lo=0,hi=0;void add(int64_t x){lo=std::min(lo,x);hi=std::max(hi,x);}U osc()const{return hi-lo;}};
static void discrepancy78(U E,int depth,int base,bool bi){
 Rank r;r.start(100,7);Fold w(r,depth,E,bi);U W=w.W;
 std::vector<std::array<U,8>> a; a.reserve(W);std::array<U,8> totals{};U tests=0,baseHits=0;
 for(U x=1;x<=W;++x){bool ok=true;for(int j=0;j<base;++j){U h=r.primes[j];++tests;if(x%h==0||(bi&&x%h==E%h)){ok=false;break;}}
  U m=0,p=0;if(ok){++baseHits;for(int j=base;j<depth;++j){U h=r.primes[j];++tests;m+=x%h==0;p+=bi&&x%h==E%h;}}
  U raw=m+p,cm=m>0,cp=p>0,over=cm&&cp,C=cm||cp,D=raw-C,S=ok&&!C;
  std::array<U,8> row{U(ok),raw,D,C,cm,cp,over,S};for(U j=0;j<8;++j)totals[j]+=row[j];a.push_back(row);
 }
 assert(totals[7]==w.residues.size()&&totals[1]==totals[2]+totals[3]&&totals[4]+totals[5]==totals[3]+totals[6]);
 std::array<U,8> rank{};std::array<Osc,8> os;U identity=0;
 for(U x=1;x<=W;++x){std::array<int64_t,8>d{};for(U j=0;j<8;++j){rank[j]+=a[x-1][j];d[j]=int64_t(W*rank[j])-int64_t(x*totals[j]);os[j].add(d[j]);}
  assert(d[1]-d[2]==d[3]&&d[4]+d[5]-d[6]==d[3]&&d[0]-d[3]==d[7]);++identity;
 }
 // Exact independent endpoint checks across full periods using direct walk.
 U checks=0;for(U offset:{U(0),U(1),W/3,W-1})for(U width:{U(1),W/2,W,W+17}){U actual=0;for(U i=0;i<width;++i)actual+=a[(offset+i)%W][7];assert(actual==w.count(offset+1,offset+width));++checks;}
 U naive=os[1].osc()+os[2].osc();assert(naive>=os[3].osc());
 M m={{"E",E},{"bilateral",bi},{"depth",U(depth)},{"base_depth",U(base)},{"W",W},{"R",totals[0]},{"raw",totals[1]},{"debit",totals[2]},{"C",totals[3]},{"minus",totals[4]},{"plus",totals[5]},{"overlap",totals[6]},{"survivors",totals[7]},{"K_R",os[0].osc()},{"K_H",os[1].osc()},{"K_D",os[2].osc()},{"K_C",os[3].osc()},{"K_minus",os[4].osc()},{"K_plus",os[5].osc()},{"K_overlap",os[6].osc()},{"K_survivors",os[7].osc()},{"K_separate_HD",naive},{"K_separate_bilateral",os[4].osc()+os[5].osc()+os[6].osc()},{"K_naive_survivor_period",W*totals[7]},{"phase_tests",tests},{"phase_rows_materialized",W},{"prefix_discrepancy_steps",8*W},{"identity_checks",identity},{"endpoint_checks",checks},{"endpoint_reference_phase_reads",4*(1+W/2+W+W+17)},{"target_label_queries",0}};
 std::cout<<"{\"metrics\":";obj(m);std::cout<<",\"wheel_setup\":";obj(w.ops);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<"}\n";
}
// Shared source-generated cofactor supply tape, bounded by k*N and built
// only from the pre-known square bank. This is NOT a target-shell label map.
// One bit per odd cofactor slot; rank endpoints count a clipped interval.
struct CofactorTape {
 U L,H,n,words;std::vector<U> bits;std::vector<uint32_t> pref;
 U initwords=0,strikes=0,rows=0,rankSteps=0,rankQueries=0,selectQueries=0,selectComps=0,selectBits=0;
 CofactorTape(const Rank&r,U l,U h):L(lo_odd(l)),H(lastodd(h)),n((H-L)/2+1),words((n+63)/64),bits(words,~U(0)),pref(words+1,0){
  assert(L>=3&&L<=H&&exact_iroot(H,2)<=r.bank_limit);initwords=words;if(n%64)bits.back()=(U(1)<<(n%64))-1;
  for(U p:r.primes){if(p*p>H)break;if(p==2)continue;++rows;U x=oddphase(std::max(L,p*p),p,0);for(;x<=H;x+=2*p){U j=(x-L)/2;bits[j/64]&=~(U(1)<<(j%64));++strikes;}}
  for(U j=0;j<words;++j){pref[j+1]=pref[j]+__builtin_popcountll(bits[j]);++rankSteps;}
 }
 U rank(U x){++rankQueries;if(x<L)return 0;if(x>=H)return pref.back();U k=(x-L)/2+1,j=k/64,t=k%64;return pref[j]+(t?__builtin_popcountll(bits[j]&((U(1)<<t)-1)):0);}
 U select(U k){++selectQueries;assert(k>0&&k<=pref.back());U j=std::lower_bound(pref.begin(),pref.end(),k,[&](uint32_t a,U b){++selectComps;return a<b;})-pref.begin()-1;U b=bits[j],i=k-pref[j];while(i>1){b&=b-1;--i;++selectBits;}assert(b);return L+2*(64*j+__builtin_ctzll(b));}
 M ops()const{return {{"cofactor_slots_encoded",n},{"word_entries_initialized",initwords},{"prefix_entries_initialized",words+1},{"bank_source_rows",rows},{"square_onset_strike_attempts",strikes},{"prefix_popcount_steps",rankSteps},{"rank_queries",rankQueries},{"select_queries",selectQueries},{"select_binary_comparisons",selectComps},{"select_bit_steps",selectBits},{"generated_cofactor_prime_population",pref.back()}};}
};
static void tape78(U N,U K,int depth){
 assert(N>=100000&&N<=10000000&&K>=2&&K<=32&&depth>=4&&depth<=7);
 U L=N*N+1,H=N*N+2*N,z=4*exact_iroot(N,2)+1;
 Rank r;r.start(N,7);Fold physical(r,7,0,false),quotient(r,depth,0,false);HeadCarrier R(r,physical,7,L,H,z,0,false);
 CofactorTape t(r,N+1,K*N);
 U first=r.pi0[z],end=r.primes.size(),C=0,tapeC=0,residC=0,rows=0,phaseTests=0,cofs=0,rankReads=0,selectReads=0,rootQueries=0,divisions=0,bsearch=0;
 U bound=std::max(H/(K*N+1)+1,exact_iroot(H,3)+1),split=std::lower_bound(r.primes.begin()+first,r.primes.end(),bound,[&](U a,U b){++bsearch;return a<b;})-r.primes.begin();
 U zeroRows=0,zeroSlabs=0,multiZero=0,positive=0,tapeSupportOne=0,tapePositiveOne=0,residSupportOne=0,tapeSlabs=0,residSlabs=0,tapeRows=0,residRows=0,nonleast=0;
 for(U i=first;i<end;){U q=r.primes[i],lo=(L-1)/q,hi=H/q;divisions+=2;bool use=i>=split;U stop=use?end:split;
  U a,c;if(use){assert(U128(q)*q*q>H&&lo>=N&&hi<=K*N);a=t.rank(lo);c=t.rank(hi);++tapeSlabs;}else{a=quotient.upto(lo);c=quotient.upto(hi);rankReads+=2;++residSlabs;}
  if(a==c){U lim=N;if(a){U u=use?t.select(a):quotient.at(a);selectReads+=!use;lim=std::min(lim,(L-1)/u);++divisions;}
   U j=i+1;if(j<stop&&r.primes[j]<=lim)j=std::upper_bound(r.primes.begin()+j,r.primes.begin()+stop,lim,[&](U x,U y){++bsearch;return x<y;})-r.primes.begin();
   U len=j-i;assert(len);zeroRows+=len;++zeroSlabs;multiZero+=len>1;rows+=len;if(use)tapeRows+=len;else residRows+=len;i=j;continue;}
  ++rows;++positive;
  if(use){++tapeRows;tapeC+=c-a;C+=c-a;tapeSupportOne+=hi-lo==1;tapePositiveOne+=c-a==1;}
  else{++residRows;U own=0,hmax=std::min(q-1,exact_iroot(hi,2));++rootQueries;U cap=r.pi0[hmax];residSupportOne+=c-a==1;
   for(U k=a+1;k<=c;++k){U u=quotient.at(k);++selectReads;++cofs;bool ok=true;for(U j=depth;j<cap;++j){++phaseTests;if(u%r.primes[j]==0){ok=false;nonleast+=r.primes[j]>z;break;}}own+=ok;}residC+=own;C+=own;}
  ++i;
 }
 assert(rows==end-first&&C==tapeC+residC&&R.R>=C&&tapeRows+residRows==rows);
 M m={{"N",N},{"K",K},{"z",z},{"R",R.R},{"C",C},{"floor",R.R-C},{"cofactor_tape_upper",K*N},{"tape_source_threshold",bound},{"tape_owned_capacity",tapeC},{"residual_owned_capacity",residC},{"physical_W",physical.W},{"quotient_W",quotient.W},{"target_label_queries",0},{"tail_destination_products_materialized",0},{"separate_raw_or_debit_supplier_calls",0}};
 M o={{"source_labels_covered",rows},{"rank_slabs",tapeSlabs+residSlabs},{"tape_source_labels_covered",tapeRows},{"residual_source_labels_covered",residRows},{"tape_slabs",tapeSlabs},{"residual_slabs",residSlabs},{"zero_source_labels_retired",zeroRows},{"zero_slabs",zeroSlabs},{"multi_source_zero_slabs",multiZero},{"positive_slabs",positive},{"tape_support_one_physical_intervals",tapeSupportOne},{"tape_support_one_positive_rank_counts",tapePositiveOne},{"residual_support_one_prefix_intervals",residSupportOne},{"remaining_cofactor_phase_tests",phaseTests},{"residual_cofactor_candidates",cofs},{"residual_rank_reads",rankReads},{"residual_select_reads",selectReads},{"square_root_queries",rootQueries},{"endpoint_divisions",divisions},{"rank_plateau_binary_search_comparisons",bsearch},{"residual_nonleast_rejections",nonleast}};
 std::cout<<"{\"metrics\":";obj(m);std::cout<<",\"owner_operations\":";obj(o);std::cout<<",\"cofactor_tape_operations\":";obj(t.ops());std::cout<<",\"physical_head_operations\":";obj(R.ops);std::cout<<",\"physical_wheel_setup\":";obj(physical.ops);std::cout<<",\"quotient_wheel_setup\":";obj(quotient.ops);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<"}\n";
}

// Symbolic Prefix promotion beyond the allocated base wheel. No CRT product
// table at the expanded depth. The preimage of the two head phases is an
// affine quotient interval with target E * q^{-1} mod Wprev.
struct SymPrefix {
 const Rank&r;int base,depth;bool bi;std::vector<U> W,B0,inv;std::map<U,std::vector<uint32_t>> tables;
 U calls=0,empties=0,baseReads=0,baseBuilds=0,baseEntries=0,baseTests=0,fullFolds=0,fullPeriods=0,densityTests=0,phaseClips=0,emptyPhases=0,inverseMults=0,discrepancyChecks=0;
 SymPrefix(const Rank&rr,int b,int d,bool bilateral):r(rr),base(b),depth(d),bi(bilateral),W(d+1,1),B0(d+1,1),inv(d+1,0){
  assert(base>=3&&base<=6&&depth>=base&&depth<=12);
  for(int k=1;k<=depth;++k){U q=r.primes[k-1];assert(U128(W[k-1])*q<=UINT64_MAX);W[k]=W[k-1]*q;B0[k]=B0[k-1]*(q-1);
   if(k>base){U mod=W[k-1],e=B0[k-1]-1,a=q%mod,v=1;while(e){if(e&1){v=U128(v)*a%mod;++inverseMults;}e>>=1;if(e){a=U128(a)*a%mod;++inverseMults;}}assert(U128(v)*q%mod==1);inv[k]=v;}}
 }
 U density(int k,U E){U B=1;for(int j=0;j<k;++j){U q=r.primes[j];++densityTests;B*=q-(bi&&E%q?2:1);}return B;}
 const std::vector<uint32_t>& table(U E){E=bi?E%W[base]:0;auto it=tables.find(E);if(it!=tables.end())return it->second;++baseBuilds;std::vector<uint32_t> t(W[base]+1);baseEntries+=t.size();
  for(U x=1;x<=W[base];++x){bool ok=true;for(int j=0;j<base;++j){U q=r.primes[j];++baseTests;if(x%q==0||(bi&&x%q==E%q)){ok=false;break;}}t[x]=t[x-1]+ok;}
  assert(t.back()==density(base,E));return tables.emplace(E,std::move(t)).first->second;
 }
 U count(int k,U E,U l,U h){++calls;if(l>h||!h){++empties;return 0;}if(!l)l=1;U w=W[k];E=bi?E%w:0;
  if(k==base){auto &t=table(E);auto F=[&](U x){++baseReads;return (x/w)*t.back()+t[x%w];};return F(h)-F(l-1);}
  U len=h-l+1,cycles=len/w,rem=len%w,ans=0;if(cycles){++fullFolds;fullPeriods+=cycles;ans=cycles*density(k,E);}if(!rem)return ans;
  // Translate the remaining consecutive interval into the period (it may
  // cross the boundary, which the recursive quotient clips also support).
  l=(l-1)%w+1;h=l+rem-1;
  U q=r.primes[k-1],prev=W[k-1],e2=bi?U(U128(E)*inv[k]%prev):0;
  U old=count(k-1,E,l,h),debit=0;
  for(U side=0;side<(bi&&E%q?2U:1U);++side){U phase=side?E%q:0;
    // Iterate the second phase only when distinct in the bilateral case.
    U x=firstphase(l,q,phase);++phaseClips;if(x<=h){U y0=(x-phase)/q,y1=y0+(h-x)/q,s=U(U128(phase)*inv[k]%prev);debit+=count(k-1,e2,y0+s,y1+s);}else ++emptyPhases;
  }
  assert(old>=debit);return ans+old-debit;
 }
 // Check exact discrepancy transport on any clipped physical interval.
 void check_discrepancy(int k,U E,U l,U h,U actual){if(k==base)return;U q=r.primes[k-1],prev=W[k-1],len=h-l+1,e2=bi?U(U128(E)*inv[k]%prev):0,nu=(bi&&E%q)?2:1;
  U B=density(k-1,E);assert(B==density(k-1,e2)&&density(k,E)==(q-nu)*B);
  U old=count(k-1,E,l,h),debit=0,nTotal=0;I128 sumDelta=0;
  for(U side=0;side<nu;++side){U a=side?E%q:0,x=firstphase(l,q,a),n=0,c=0;if(x<=h){U y0=(x-a)/q,s=U(U128(a)*inv[k]%prev);n=(h-x)/q+1;
    // y0+s=0 is possible on the zero phase for l=0 only; current
    // physical clips are positive, so the quotient length is unchanged.
    assert(y0+s>0);c=count(k-1,e2,y0+s,y0+s+n-1);}
   nTotal+=n;debit+=c;sumDelta+=I128(prev)*c-I128(n)*B;I128 t=I128(len)-I128(q)*n;assert(t>=-I128(q-1)&&t<=I128(q-1));}
  assert(old==actual+debit);I128 Dold=I128(prev)*old-I128(len)*B,Dnew=I128(W[k])*actual-I128(len)*(q-nu)*B;
  I128 boundary=I128(nu)*len-I128(q)*nTotal;assert(boundary>=-I128(nu)*(q-1)&&boundary<=I128(nu)*(q-1));assert(Dnew==I128(q)*(Dold-sumDelta)+I128(B)*boundary);++discrepancyChecks;
 }
 M data()const{return {{"recursive_calls",calls},{"empty_calls",empties},{"base_rank_reads",baseReads},{"base_phase_tables",baseBuilds},{"base_prefix_entries",baseEntries},{"base_phase_tests",baseTests},{"complete_period_folds",fullFolds},{"complete_periods_represented",fullPeriods},{"density_prime_tests",densityTests},{"affine_phase_clips",phaseClips},{"empty_affine_phases",emptyPhases},{"inverse_modular_multiplications",inverseMults},{"discrepancy_identity_checks",discrepancyChecks},{"expanded_period_entries_materialized",0}};}
};
// Independent phase reference: CRT density for complete cycles, direct
// physical modular membership for the remaining clip; never target primality.
static U phase_reference(const Rank&r,int depth,U W,U E,bool bi,U l,U h,U&tests,U&slots){U len=h-l+1,B=1;for(int j=0;j<depth;++j){U q=r.primes[j];B*=q-(bi&&E%q?2:1);}U n=(len/W)*B,rem=len%W;for(U i=0;i<rem;++i){U x=l+i;bool ok=true;++slots;for(int j=0;j<depth;++j){U q=r.primes[j];++tests;if(x%q==0||(bi&&x%q==E%q)){ok=false;break;}}n+=ok;}return n;}
static void symbolic78(U E,int base,bool bi){
 Rank r;r.start(100000,base);std::cout<<"{\"E\":"<<E<<",\"base_depth\":"<<base<<",\"bilateral\":"<<int(bi)<<",\"results\":[";bool first=true;
 for(int d:{7,8,9,10,11,12}){SymPrefix S(r,base,d,bi);U W=S.W[d],B=S.density(d,E),refTests=0,refSlots=0;std::vector<std::pair<U,U>> clips;
  if(bi){assert(E>=518400);clips.push_back({252,E/2-1});}
  else{clips.push_back({1000000000001ULL,1000002000000ULL});clips.push_back({100000000000001ULL,100000020000000ULL});U N=100000,z=4*exact_iroot(N,2)+1;for(U p:{U(r.primes[r.pi0[z]]),U(r.primes[r.pi0[N/2]]),U(r.primes.back())})clips.push_back({ceildiv(N*N+1,p),(N*N+2*N)/p});}
  clips.push_back({W+17,4*W+12361});clips.push_back({W-13,W+113});
  std::vector<M> rs;for(auto [l,h]:clips){U a=S.count(d,E,l,h),c=phase_reference(r,d,W,E,bi,l,h,refTests,refSlots);assert(a==c);S.check_discrepancy(d,E,l,h,a);rs.push_back({{"L",l},{"U",h},{"retained",a},{"reference_retained",c},{"complete_periods",(h-l+1)/W}});}
  if(!first){std::cout<<',';}first=false;std::cout<<"{\"metrics\":";obj({{"depth",U(d)},{"W",W},{"B",B},{"reference_phase_tests",refTests},{"reference_phase_slots",refSlots},{"verified_clips",rs.size()}});std::cout<<",\"operations\":";obj(S.data());std::cout<<",\"clips\":[";for(U i=0;i<rs.size();++i){if(i)std::cout<<',';obj(rs[i]);}std::cout<<"]}";
 }
 std::cout<<"],\"bank_setup\":";obj(r.setup);std::cout<<"}\n";
}

// Macro capacity for all q in a high LPF block. The wide shell gives
// unique cofactor u>N: two odd q would differ by >=2 and their products
// by >2N. With q^3>U, canonical cofactors must be prime. Count the
// entire cofactor envelope ONCE, not the Cartesian product q x u.
static void macro78(U N,U groups,U cutmode){
 assert(N>=100000&&N<=10000000&&groups>=1&&groups<=1024&&cutmode<=1);
 U L=N*N+1,H=N*N+2*N,z=4*exact_iroot(N,2)+1,K=2;
 Rank r;r.start(N,7);Fold w(r,7,0,false);HeadCarrier R(r,w,7,L,H,z,0,false);CofactorTape t(r,N+1,K*N);
 U first=r.pi0[z],end=r.primes.size(),bound=std::max(H/(K*N+1)+1,exact_iroot(H,3)+1),splitComparisons=0,split=std::lower_bound(r.primes.begin()+first,r.primes.end(),bound,[&](U a,U b){++splitComparisons;return a<b;})-r.primes.begin();
 assert(split<end);U residual=0,phaseTests=0,rankReads=0,selectReads=0,cof=0,slabs=0,zeroRows=0,lowLabels=0,roots=0,divs=0,comparisons=0;
 for(U i=first;i<split;){U q=r.primes[i],lo=(L-1)/q,hi=H/q;divs+=2;U a=w.upto(lo),b=w.upto(hi);rankReads+=2;++slabs;
  if(a==b){U lim=N;if(a){lim=(L-1)/w.at(a);++selectReads;++divs;}U j=i+1;if(j<split&&r.primes[j]<=lim)j=std::upper_bound(r.primes.begin()+j,r.primes.begin()+split,lim,[&](U u,U v){++comparisons;return u<v;})-r.primes.begin();zeroRows+=j-i;lowLabels+=j-i;i=j;continue;}
  U hmax=std::min(q-1,exact_iroot(hi,2));++roots;if(cutmode)hmax=std::min(hmax,z);U cap=r.pi0[hmax];
  for(U j=a+1;j<=b;++j){U u=w.at(j);++selectReads;++cof;bool ok=true;for(U s=7;s<cap;++s){++phaseTests;if(u%r.primes[s]==0){ok=false;break;}}residual+=ok;}
  ++i;++lowLabels;
 }
 U n=end-split,stride=ceildiv(n,groups),highCap=0,blk=0,one=0,maxSize=0,envSum=0,paritySum=0;std::vector<M> block;
 for(U i=split;i<end;i+=stride){U j=std::min(end,i+stride),a=r.primes[i],b=r.primes[j-1];assert(U128(a)*a*a>H);U l=(L-1)/b,h=H/a;assert(l>=N&&h<=K*N);U env=t.rank(h)-t.rank(l),par=(j-i)*((H-L)/(2*a)+1);U cap=std::min(env,par);highCap+=cap;envSum+=env;paritySum+=par;++blk;one+=j-i==1;maxSize=std::max(maxSize,j-i);block.push_back({{"source_count",j-i},{"source_lo",a},{"source_hi",b},{"cofactor_envelope_lo_exclusive",l},{"cofactor_envelope_hi_inclusive",h},{"envelope_prime_rank_cap",env},{"parity_slot_cap",par},{"cap",cap}});}
 assert(lowLabels==split-first&&n+lowLabels==end-first);U cap=residual+highCap;
 M m={{"N",N},{"z",z},{"R",R.R},{"residual_cap",residual},{"macro_high_cap",highCap},{"total_cap",cap},{"floor",sub0(R.R,cap)},{"residual_exact",cutmode==0},{"macro_source_labels_covered",n},{"macro_individual_source_capacity_evaluations",0},{"macro_blocks",blk},{"macro_single_source_blocks",one},{"macro_max_source_count",maxSize},{"macro_envelope_sum",envSum},{"macro_parity_sum",paritySum},{"target_label_queries",0},{"tail_destination_products_materialized",0}};
 M o={{"residual_source_labels_covered",lowLabels},{"residual_rank_slabs",slabs},{"residual_zero_source_labels_retired",zeroRows},{"residual_cofactor_candidates",cof},{"remaining_cofactor_phase_tests",phaseTests},{"period_rank_reads",rankReads},{"period_select_reads",selectReads},{"square_root_queries",roots},{"endpoint_divisions",divs},{"rank_plateau_binary_search_comparisons",comparisons},{"macro_split_rank_search_comparisons",splitComparisons},{"macro_endpoint_source_rank_reads",2*blk},{"macro_envelope_rank_reads",2*blk},{"macro_interval_divisions",3*blk}};
 std::cout<<"{\"metrics\":";obj(m);std::cout<<",\"operations\":";obj(o);std::cout<<",\"cofactor_tape_operations\":";obj(t.ops());std::cout<<",\"physical_head_operations\":";obj(R.ops);std::cout<<",\"wheel_setup\":";obj(w.ops);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<",\"blocks\":[";for(U i=0;i<block.size();++i){if(i)std::cout<<',';obj(block[i]);}std::cout<<"]}\n";
}
// Upper owner capacity using only a selected earlier-source cutoff. This
// is a real truncated execution, not a retrospective threshold histogram.
static void cap78(U N,U cutoff){
 assert(N>=100000&&N<=10000000&&cutoff>=17);
 U L=N*N+1,H=N*N+2*N,z=4*exact_iroot(N,2)+1;Rank r;r.start(N,7);Fold w(r,7,0,false);HeadCarrier R(r,w,7,L,H,z,0,false);
 U first=r.pi0[z],end=r.primes.size(),cap=0,tests=0,slots=0,rank=0,select=0,rows=0,slabs=0,zero=0,bsearch=0,roots=0;
 for(U i=first;i<end;){U q=r.primes[i],lo=(L-1)/q,hi=H/q,a=w.upto(lo),b=w.upto(hi);rank+=2;++slabs;
  if(a==b){U lim=N;if(a){lim=(L-1)/w.at(a);++select;}U j=i+1;if(j<end&&r.primes[j]<=lim)j=std::upper_bound(r.primes.begin()+j,r.primes.end(),lim,[&](U x,U y){++bsearch;return x<y;})-r.primes.begin();zero+=j-i;rows+=j-i;i=j;continue;}
  U hmax=std::min({q-1,exact_iroot(hi,2),cutoff});++roots;U k=r.pi0[hmax];for(U j=a+1;j<=b;++j){U u=w.at(j);++select;++slots;bool ok=true;for(U s=7;s<k;++s){++tests;if(u%r.primes[s]==0){ok=false;break;}}cap+=ok;}++i;++rows;
 }
 assert(rows==end-first);std::cout<<"{\"metrics\":";obj({{"N",N},{"z",z},{"cutoff",cutoff},{"R",R.R},{"C_upper",cap},{"floor",sub0(R.R,cap)},{"target_label_queries",0},{"tail_destination_products_materialized",0}});std::cout<<",\"operations\":";obj({{"remaining_cofactor_phase_tests",tests},{"cofactor_slots",slots},{"period_rank_reads",rank},{"period_select_reads",select},{"source_labels_covered",rows},{"rank_slabs",slabs},{"zero_source_labels_retired",zero},{"rank_plateau_binary_search_comparisons",bsearch},{"square_root_queries",roots}});std::cout<<",\"physical_head_operations\":";obj(R.ops);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<",\"wheel_setup\":";obj(w.ops);std::cout<<"}\n";
}
static void old78(U N){U L=N*N+1,H=N*N+2*N,z=4*exact_iroot(N,2)+1;Rank r;r.start(N,7);Fold w(r,7,0,false);M physical,tail;U R=rough_count(r,w,7,z,L,H,physical),Hraw=0;for(U q:r.primes)if(q>z)Hraw+=rough_count(r,w,7,z,ceildiv(L,q),H/q,tail);std::cout<<"{\"metrics\":";obj({{"N",N},{"R",R},{"raw",Hraw},{"target_label_queries",0}});std::cout<<",\"physical_scan_operations\":";obj(physical);std::cout<<",\"tail_scan_operations\":";obj(tail);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<",\"wheel_setup\":";obj(w.ops);std::cout<<"}\n";}

int main(int argc,char**argv){assert(argc>=3);std::string mode=argv[1];U n=std::stoull(argv[2]);if(mode=="wide"){assert(argc==4);wide78(n,std::stoi(argv[3]));}else if(mode=="tape"){assert(argc==5);tape78(n,std::stoull(argv[3]),std::stoi(argv[4]));}else if(mode=="gold"){assert(argc==4);gold78(n,std::stoull(argv[3]));}else if(mode=="disc"){assert(argc==6);discrepancy78(n,std::stoi(argv[3]),std::stoi(argv[4]),std::stoi(argv[5])!=0);}else if(mode=="sym"){assert(argc==5);symbolic78(n,std::stoi(argv[3]),std::stoi(argv[4])!=0);}else if(mode=="macro"){assert(argc==5);macro78(n,std::stoull(argv[3]),std::stoull(argv[4]));}else if(mode=="cap"){assert(argc==4);cap78(n,std::stoull(argv[3]));}else if(mode=="old"){assert(argc==3);old78(n);}else if(mode=="bank"){Rank r;r.start(n,7);std::cout<<"{\"primes\":[";for(U i=0;i<r.primes.size();++i){if(i)std::cout<<',';std::cout<<r.primes[i];}std::cout<<"],\"setup\":";obj(r.setup);std::cout<<"}\n";}else return 2;}
