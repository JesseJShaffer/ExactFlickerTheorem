// R77: exact ordered prime-rank slabs and paired quotient masks.
// Imported R76 forecast helpers are unchanged; no target-product enumeration in new suppliers.
#include "r76_helpers.inc"
struct DebitCounts { U distinct=0,repeated=0,cube=0,highdistinct=0,highrepeated=0; };
// Count strict p<q<r by rank-stable signed endpoint slabs. A whole q block
// is counted at once, without producing q*r or p*q*r. Repeated factors
// p^2*r use one rank interval; p^3 is excluded from duplicate credit.
static DebitCounts rank_debits(const Rank &r,U L,U H,U z,U b,M &m,bool jump){
 U first=r.pi0[z];DebitCounts out; U p0=r.primes[first],B=r.bank_limit;
 assert(U128(p0)*p0*p0*p0>H&&U128(p0)*p0*B>H); // triple factors strictly within square bank
 assert(U128(p0)*(b+1)*(b+1)>H); // at most one high factor
 U bc=r.pi0[b];
 for(U i=first;i<r.primes.size();++i){U p=r.primes[i];if(U128(p)*p*p>H)break;
  ++m["strict_first_source_rows"]; U v=(L-1)/p,u=H/p;
  U hi=exact_iroot(u,2),split=exact_iroot(v,2);m["strict_root_queries"]+=2;
  U j=i+1,end=r.pi0[hi];++m["strict_upper_rank_reads"];
  while(j<end){U q=r.primes[j],hiR=u/q,loR=v/q;assert(hiR<=B&&loR<=B);
   U a=r.pi0[loR],c=r.pi0[hiR];m["strict_endpoint_rank_reads"]+=2;m["strict_endpoint_divisions"]+=2;
   // For a rank plateau at upper k, floor(u/q)>=prime[k-1].
   // At q>sqrt(v), order r>q replaces the lower bound; integrate its rank slope.
   bool triangle=q>split;U stop=hi;
   if(jump){assert(c);stop=std::min(stop,u/r.primes[c-1]);++m["rank_plateau_divisions"];
    if(!triangle){assert(a);stop=std::min({stop,split,v/r.primes[a-1]});++m["rank_plateau_divisions"];}}
   else stop=q;
   U e=std::min(end,U(r.pi0[stop]));++m["slab_boundary_rank_reads"];assert(e>j);
   U n=e-j,sum=0,high=0;
   if(!triangle){assert(a>=e);sum=n*(c-a);high=n*(c-std::max(a,std::min(bc,c)));}
   else{assert(c>=e);sum=n*c-(j+1+e)*n/2;U jh=std::max(j,std::min(e,bc));
    // For rank(q)<=bc, high r count is max(c-bc,0); above it use triangle.
    U n1=jh-j,n2=e-jh;high=n1*(c-std::min(bc,c))+n2*c-(jh+1+e)*n2/2;}
   assert(high<=sum);out.distinct+=sum;out.highdistinct+=high;
   ++m["strict_slabs"];m["strict_q_labels_covered"]+=n;m["strict_nonempty_slabs"]+=sum>0;
   m["strict_nonempty_multi_q_slabs"]+=sum>0&&n>1;m["strict_multi_q_slabs"]+=n>1;
   m["strict_single_q_slabs"]+=n==1;m["strict_zero_mass_q_labels_retired"]+=sum==0?n:0;
   m["strict_max_q_labels_in_slab"]=std::max(m["strict_max_q_labels_in_slab"],n);
   j=e;
  }
 }
 for(U i=first;i<r.primes.size();++i){U p=r.primes[i];if(U128(p)*p*p0>H)break;
  ++m["repeated_source_rows"];U lo=std::max(p0,ceildiv(L,p*p)),hi=H/(p*p);if(lo>hi)continue;assert(hi<=B);
  U a=r.pi0[lo-1],c=r.pi0[hi];m["repeated_rank_reads"]+=2;U same=(lo<=p&&p<=hi);U n=c-a-same;
  out.cube+=same;out.repeated+=n;assert(p<=b);out.highrepeated+=c-std::max(a,std::min(c,bc));
 }
 return out;
}
static U curved(U N){U l=0,h=N+1;U128 t=U128(N)*N*N;while(h-l>1){U m=l+(h-l)/2;U128 x=U128(m)*m*m*m;if(x<=t)l=m;else h=m;}return l;}
static void wide77(U N,int depth,bool raw,bool debit=true){
 U L=N*N+1,H=N*N+2*N,z=4*exact_iroot(N,2)+1,b=curved(N);Rank r;r.start(N,depth);M m,control,ro,met;
 DebitCounts c,d;if(debit){c=rank_debits(r,L,H,z,b,m,true);d=rank_debits(r,L,H,z,b,control,false);}
 assert(c.distinct==d.distinct&&c.repeated==d.repeated&&c.cube==d.cube&&c.highdistinct==d.highdistinct&&c.highrepeated==d.highrepeated);
 U D=2*c.distinct+c.repeated,high=c.highdistinct+c.highrepeated;
 met={{"N",N},{"z",z},{"L",L},{"U",H},{"curved_floor",b},{"W",r.periods[depth]},{"strict_non_aliasing",r.periods[depth]<H-L},{"three_distinct",c.distinct},{"two_distinct_repeated",c.repeated},{"pure_cubes",c.cube},{"star_credit",D},{"star_low_high",high},{"star_low_low",D-high},{"credit_destination_products_materialized",0},{"target_label_queries",0},{"raw_supplier_enabled",raw},{"debit_supplier_enabled",debit}};
 M wo;if(raw){Fold w(r,depth,0,false);U R=rough_count(r,w,depth,z,L,H,ro),Hraw=0,highraw=0;
  for(U q:r.primes){if(q<=z)continue;U n=rough_count(r,w,depth,z,ceildiv(L,q),H/q,ro);++ro["raw_source_rows"];Hraw+=n;if(q>b)highraw+=n;}
  assert(R+D>=Hraw);met["R"]=R;met["raw"]=Hraw;met["raw_curved"]=highraw;met["floor"]=R+D-Hraw;wo=w.ops;
 }
 std::cout<<"{\"metrics\":";obj(met);std::cout<<",\"rank_slab_operations\":";obj(m);std::cout<<",\"unbatched_rank_control\":";obj(control);std::cout<<",\"legacy_raw_operations\":";obj(ro);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<",\"wheel_setup\":";obj(wo);std::cout<<"}\n";
}
// Inverse table for prime source moduli, not target factorization. Native
// bank primes only. Each row recurrence follows i * inv(i) = 1 mod h.
struct Tables {
 std::vector<std::vector<uint32_t>> inv; std::vector<std::vector<U>> word;M ops;
 explicit Tables(const Rank&r){inv.resize(r.primes.size());word.resize(r.primes.size());for(U i=0;i<r.primes.size();++i){U h=r.primes[i];if(h==2)continue;
  inv[i].resize(h);inv[i][1]=1;ops["inverse_entries_allocated"]+=h;
  for(U j=2;j<h;++j){inv[i][j]=h-(h/j)*inv[i][h%j]%h;++ops["inverse_recurrence_steps"];}
  // For h>64, the exact one-word phase mask is either zero or a single bit.
  if(h<=64){word[i].assign(h,0);ops["small_phase_word_entries"]+=h;for(U j=0;j<64;++j){word[i][j%h]|=U(1)<<j;++ops["small_phase_bit_construction_steps"];}}
 }}
 U pattern(U i,U h,U residue)const{return h<=64?word[i][residue]:residue<64?(U(1)<<residue):0;}
};
struct MaskOps{U clips=0,empty=0,initwords=0,rows=0,constant=0,phase=0,wordops=0,strided=0,wholezero=0,pop=0,one=0,positive=0,headrows=0,ownerrows=0,early=0,alivewords=0;M data()const{return {{"progression_clips",clips},{"empty_clips",empty},{"quotient_words_initialized",initwords},{"phase_rows",rows},{"constant_phase_rows",constant},{"inverse_phase_reads",phase},{"quotient_word_and_ops",wordops},{"strided_quotient_bit_clears",strided},{"whole_mask_zero",wholezero},{"popcount_words",pop},{"support_one_clips",one},{"nonempty_clips",positive},{"head_rows",headrows},{"earlier_owner_rows",ownerrows},{"early_retired_rows",early},{"liveness_word_reads",alivewords}};}};
struct QMask{
 U n,A,D;std::vector<U> v;MaskOps &o;
 QMask(U nn,U aa,U dd,MaskOps&op):n(nn),A(aa),D(dd),o(op){++o.clips;if(!n){++o.empty;return;}++o.positive;o.one+=n==1;v.assign((n+63)/64,~U(0));o.initwords+=v.size();if(n%64)v.back()=(U(1)<<(n%64))-1;}
 bool alive(){for(U w:v){++o.alivewords;if(w)return true;}return false;}
 // Exclude x = A+D*t ≡ target mod h, no materialization of x(t).
 void exclude(const Tables&T,U i,U h,U target,bool head){++o.rows;if(head)++o.headrows;else ++o.ownerrows;
  U d=D%h,a=A%h,t=(target%h+h-a)%h;if(!d){++o.constant;if(!t){for(U &w:v){w=0;++o.wordops;}++o.wholezero;}return;}
  U res=t*T.inv[i][d]%h;++o.phase;
  if(v.size()==1){v[0]&=~T.pattern(i,h,res);++o.wordops;return;}
  if(h<=64){U phase=res;for(U &w:v){w&=~T.pattern(i,h,phase);++o.wordops;phase=(phase+h-64%h)%h;}}
  else for(U j=res;j<n;j+=h){v[j/64]&=~(U(1)<<(j%64));++o.strided;}
 }
 U card(){U n0=0;for(U w:v){n0+=__builtin_popcountll(w);++o.pop;}return n0;}
};
static U qcount(const Rank&r,const Tables&T,U E,U z,U A,U D,U n,U leftOwner,U rightOwner,bool canonical,MaskOps&ops,U* raw=nullptr,std::vector<U>* saved=nullptr){
 QMask m(n,A,D,ops);if(!n)return 0;U head=r.pi0[z];
 for(U i=1;i<head;++i){U h=r.primes[i];m.exclude(T,i,h,0,true);if(E%h)m.exclude(T,i,h,E%h,true);if(!m.alive()){++ops.early;if(raw)*raw=0;return 0;}}
 if(raw){*raw=m.card();}if(canonical){
  for(U i=head;i<leftOwner;++i){m.exclude(T,i,r.primes[i],0,false);if(!m.alive()){++ops.early;return 0;}}
  for(U i=head;i<rightOwner;++i){U h=r.primes[i];m.exclude(T,i,h,E%h,false);if(!m.alive()){++ops.early;return 0;}}
 }
 U answer=m.card();if(saved)*saved=std::move(m.v);return answer;
}
static U qlen(U l,U h,U mod,U res,U& a){if(l>h)return 0;a=oddphase(l,mod,res);return a>h?0:(h-a)/(2*mod)+1;}
static void gold77(U E,U z,U G){Rank r;r.start(exact_iroot(E,2),7);Tables T(r);U first=r.pi0[z],p0=r.primes[first],L=lo_odd(z+1),H=lastodd(E/2-1),pEnd=r.pi0[exact_iroot(H,2)],qEnd=r.pi0[exact_iroot(E-L,2)];bool semi=U128(p0)*p0*p0>E;
 MaskOps car,arm,pair;U V=qcount(r,T,E,z,L,2,(H-L)/2+1,first,first,false,car);U rm=0,rp=0,cm=0,cp=0;M met,op;std::vector<U> aBlocks(ceildiv(pEnd-first,G)),bBlocks(ceildiv(qEnd-first,G));
 for(U i=first;i<pEnd;++i){U p=r.primes[i],a=0,n=qlen(std::max(L,p*p),H,p,0,a),raw=0;U c=qcount(r,T,E,z,a,2*p,n,i,first,!semi,arm,&raw);rm+=raw;cm+=c;aBlocks[(i-first)/G]+=c;++op["arm_source_rows"];}
 for(U i=first;i<qEnd;++i){U q=r.primes[i],a=0,n=qlen(L,std::min(H,E-q*q),q,E%q,a),raw=0;U c=qcount(r,T,E,z,a,2*q,n,first,i,!semi,arm,&raw);rp+=raw;cp+=c;bBlocks[(i-first)/G]+=c;++op["arm_source_rows"];}
 U mass=0,credit=0,diag=0,blocks=0,multiblocks=0,nonzeroPairs=0;std::vector<U> blockMass(aBlocks.size()*bBlocks.size());
 // Block-level pigeonhole is a valid lower bound with no pair visit, but
 // sum of pair-block lower bounds is disjoint ONLY for canonical owner groups.
 // First test it and then exact quotient-mask SUM receiver on residual blocks.
 U pigeon=0;for(U a:aBlocks)for(U b:bBlocks){++op["macroblock_pigeonhole_tests"];pigeon+=sub0(a+b,V);}
 for(U i=first;i<pEnd;++i)for(U j=first;j<qEnd;++j){++op["ordered_source_pair_visits"];U p=r.primes[i],q=r.primes[j],l=std::max(L,p*p),h=std::min(H,E-q*q),mod,res,a=0;
  if(l>h){++op["empty_onset_pairs"];continue;}if(i==j){if(E%p){++op["incompatible_diagonal_pairs"];continue;}mod=p;res=0;}
  else{mod=p*q;res=p*((E%q)*T.inv[j][p%q]%q);++op["crt_inverse_table_reads"];}
  U n=qlen(l,h,mod,res,a),raw=0;if(!n){++op["empty_pair_quotient_clips"];continue;}op["pair_quotient_slots_represented"]+=n;
  U c=qcount(r,T,E,z,a,2*mod,n,i,j,!semi,pair,&raw);mass+=raw;credit+=c;nonzeroPairs+=c>0;if(i==j)diag+=c;
  blockMass[(i-first)/G*bBlocks.size()+(j-first)/G]+=c;
 }
 for(U v:blockMass){blocks+=v>0;multiblocks+=v>1;}
 assert(cm+cp>=credit&&V+credit>=cm+cp&&credit<=std::min(cm,cp)&&pigeon<=credit);
 met={{"E",E},{"z",z},{"p0",p0},{"semiprime_regime",semi},{"V",V},{"minus_raw",rm},{"plus_raw",rp},{"minus_owner_union",cm},{"plus_owner_union",cp},{"raw_pair_mass",mass},{"canonical_overlap",credit},{"canonical_diagonal",diag},{"floor",V+credit-cm-cp},{"block_size",G},{"block_count",blockMass.size()},{"occupied_owner_blocks",blocks},{"blocks_mass_gt_one",multiblocks},{"nonempty_owner_pairs",nonzeroPairs},{"block_pigeonhole_credit",pigeon},{"target_label_queries",0},{"physical_destination_products_materialized",0},{"target_primality_bitmap_entries",0}};
 std::cout<<"{\"metrics\":";obj(met);std::cout<<",\"block_operations\":";obj(op);std::cout<<",\"carrier_mask_operations\":";obj(car.data());std::cout<<",\"arm_mask_operations\":";obj(arm.data());std::cout<<",\"pair_mask_operations\":";obj(pair.data());std::cout<<",\"table_operations\":";obj(T.ops);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<",\"owner_block_mass\":[";bool f=true;for(U v:blockMass){if(!f)std::cout<<',';f=false;std::cout<<v;}std::cout<<"]}\n";
}
// Block-union ablation: whole quotient words on common parity carrier.
// No individual source pair visits or extracted physical addresses, but
// dense source-word probes and singleton-support word masks are explicitly charged.
static void packed77(U E,U z,U G){
 Rank r;r.start(exact_iroot(E,2),7);Tables T(r);U first=r.pi0[z],L=lo_odd(z+1),H=lastodd(E/2-1),n=(H-L)/2+1,words=(n+63)/64;
 U pEnd=r.pi0[exact_iroot(H,2)],qEnd=r.pi0[exact_iroot(E-L,2)];MaskOps car;QMask v(n,L,2,car);
 for(U i=1;i<first;++i){U h=r.primes[i];v.exclude(T,i,h,0,true);if(E%h)v.exclude(T,i,h,E%h,true);}
 U V=v.card(),sourceWords=0,nonzeroSourceWords=0,singleSourceWords=0,headWords=0,nonzeroHeadWords=0,clipAnds=0,unionAnds=0,blockWords=0,blockAlloc=0,sourceRows=0,zeroHeadSkips=0,sourcePhaseUpdates=0,wordPopCounts=0,singleOwnerBlockWords=0;
 using Words=std::vector<U>;using Blocks=std::vector<Words>;
 auto build=[&](bool upper,U end){Blocks blocks;Words resolved(words,0);blockAlloc+=words;
  for(U start=first;start<end;start+=G){Words b(words,0);blockAlloc+=words;
   for(U i=start;i<std::min(start+G,end);++i){U p=r.primes[i],l=upper?L:std::max(L,p*p),h=upper?std::min(H,E-p*p):H;++sourceRows;if(l>h)continue;
    U a=oddphase(l,p,upper?E%p:0);if(a>h)continue;U k0=(a-L)/2,k1=(h-L)/2,firstWord=k0/64,lastWord=k1/64;
    U phase=(k0%p+p-(firstWord*64)%p)%p,step=64%p;
    for(U j=firstWord;j<=lastWord;++j){++sourceWords;U mask=T.pattern(i,p,phase);phase=(phase+p-step)%p;++sourcePhaseUpdates;
     if(!mask){continue;}++nonzeroSourceWords;singleSourceWords+=(mask&(mask-1))==0;
     if(!v.v[j]){++zeroHeadSkips;continue;}
     if(j==firstWord){mask&=~U(0)<<(k0%64);++clipAnds;}if(j==lastWord&&k1%64!=63){mask&=(U(1)<<(k1%64+1))-1;++clipAnds;}
     mask&=v.v[j];++headWords;nonzeroHeadWords+=mask!=0;b[j]|=mask;++unionAnds;
    }
   }
   // Canonical least-source BLOCK, not least individual source inside it.
   for(U j=0;j<words;++j){b[j]&=~resolved[j];resolved[j]|=b[j];++blockWords;singleOwnerBlockWords+=b[j]&&(b[j]&(b[j]-1))==0;}
   blocks.emplace_back(std::move(b));
  }
  return std::make_pair(std::move(blocks),std::move(resolved));
 };
 auto aa=build(false,pEnd),bb=build(true,qEnd);const auto&A=aa.first;const auto&B=bb.first;
 U cm=0,cp=0,credit=0,wordVisits=0,activeBlockCross=0,blockAnds=0,nonemptyAnds=0;std::vector<U> blockMass(A.size()*B.size());
 std::vector<std::pair<U,U>> aActive,bActive;
 for(U j=0;j<words;++j){++wordVisits;cm+=__builtin_popcountll(aa.second[j]);cp+=__builtin_popcountll(bb.second[j]);wordPopCounts+=2;aActive.clear();bActive.clear();
  for(U i=0;i<A.size();++i){++activeBlockCross;if(A[i][j])aActive.emplace_back(i,A[i][j]);}
  for(U k=0;k<B.size();++k){++activeBlockCross;if(B[k][j])bActive.emplace_back(k,B[k][j]);}
  for(auto [i,x]:aActive)for(auto [k,y]:bActive){++blockAnds;U hit=x&y;if(!hit)continue;++nonemptyAnds;U c=__builtin_popcountll(hit);++wordPopCounts;credit+=c;blockMass[i*B.size()+k]+=c;}
 }
 // A genuine non-singleton capacity-only lower bound, not intersection counting:
 // partition into tiles, only take tiles with >=2 carrier elements; count marginals.
 M tile;
 for(U width:{U(1),U(2),U(4),U(16),U(64)}){U lower=0,cells=0,eligible=0,positive=0,singleSkipped=0,maxcell=0;
  for(U j=0;j<words;j+=width){U s=0,a=0,b=0;++cells;for(U k=j;k<std::min(words,j+width);++k){s+=__builtin_popcountll(v.v[k]);a+=__builtin_popcountll(aa.second[k]);b+=__builtin_popcountll(bb.second[k]);wordPopCounts+=3;}if(s<2){singleSkipped+=s==1;continue;}++eligible;maxcell=std::max(maxcell,s);U c=sub0(a+b,s);positive+=c!=0;lower+=c;}
  assert(lower<=credit);std::string k=std::to_string(width*64);tile["credit_odd_slots_"+k]=lower;tile["cells_"+k]=cells;tile["eligible_cells_"+k]=eligible;tile["positive_cells_"+k]=positive;tile["singleton_cells_excluded_"+k]=singleSkipped;tile["max_carrier_cell_"+k]=maxcell;
 }
 assert(V+credit>=cm+cp);
 M met={{"E",E},{"z",z},{"V",V},{"minus_owner_union",cm},{"plus_owner_union",cp},{"canonical_overlap",credit},{"floor",V+credit-cm-cp},{"block_size",G},{"physical_carrier_odd_slots_encoded",n},{"individual_source_pair_visits",0},{"target_label_queries",0},{"extracted_destination_addresses",0}};
 M ops={{"source_rows",sourceRows},{"source_word_probes",sourceWords},{"source_phase_updates",sourcePhaseUpdates},{"nonzero_source_word_masks",nonzeroSourceWords},{"support_one_source_word_masks",singleSourceWords},{"source_word_head_ands",headWords},{"nonzero_head_filtered_source_words",nonzeroHeadWords},{"zero_head_words_skipped",zeroHeadSkips},{"endpoint_clip_ands",clipAnds},{"source_union_ors",unionAnds},{"owner_block_word_ands",blockWords},{"owner_block_word_ors",blockWords},{"owner_block_word_allocations",blockAlloc},{"singleton_owner_block_words",singleOwnerBlockWords},{"carrier_word_visits",wordVisits},{"block_word_liveness_tests",activeBlockCross},{"block_pair_word_ands",blockAnds},{"nonempty_block_pair_word_ands",nonemptyAnds},{"word_popcounts_including_tile_ablations",wordPopCounts}};
 std::cout<<"{\"metrics\":";obj(met);std::cout<<",\"operations\":";obj(ops);std::cout<<",\"tile_pigeonhole\":";obj(tile);std::cout<<",\"carrier_mask_operations\":";obj(car.data());std::cout<<",\"table_operations\":";obj(T.ops);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<",\"owner_block_mass\":[";bool f=true;for(U x:blockMass){if(!f)std::cout<<',';f=false;std::cout<<x;}std::cout<<"]}\n";
}
// Aggregate cell lower supplier from signed quotient prefix counts. No common
// composite-position bitmap, no paired-source loops, no extracted destinations.
// The head carrier is encoded in its own parity quotient mask. The strict
// ablation refuses every source-clip contribution with fewer than two hits.
struct RankMask {
 std::vector<U> bits,pre;U n=0;
 RankMask(std::vector<U>&&v,U len,U& setup):bits(std::move(v)),n(len){pre.assign(bits.size()+1,0);setup+=pre.size();for(U i=0;i<bits.size();++i)pre[i+1]=pre[i]+__builtin_popcountll(bits[i]);}
 U rank(U k,U& calls,U& partial)const{++calls;assert(k<=n);U i=k/64,s=k%64;assert(i<pre.size());U x=pre[i];if(s){assert(i<bits.size());x+=__builtin_popcountll(bits[i]&((U(1)<<s)-1));++partial;}return x;}
};
static void ranktile77(U E,U z){
 Rank r;r.start(exact_iroot(E,2),7);Tables T(r);U first=r.pi0[z],p0=r.primes[first],L=lo_odd(z+1),H=lastodd(E/2-1),n=(H-L)/2+1;bool semi=U128(p0)*p0*p0>E;MaskOps head,arm;
 U setup=0,calls=0,partial=0,rows=0,retired=0,clips=0,empty=0,one=0,multi=0,positive=0,onePaid=0,multiPaid=0,strictHitsSkipped=0;
 std::vector<U> widths{64,128,256,1024,4096};struct Cell{U v=0,a=0,b=0,sa=0,sb=0;};std::vector<std::vector<Cell>> cells;U V=0,cm=0,cp=0;
 std::vector<U> carrier;V=qcount(r,T,E,z,L,2,n,first,first,false,head,nullptr,&carrier);RankMask v(std::move(carrier),n,setup);
 for(U w:widths){cells.emplace_back(ceildiv(n,w));for(U j=0;j<cells.back().size();++j){U a=j*w,b=std::min(n,a+w);cells.back()[j].v=v.rank(b,calls,partial)-v.rank(a,calls,partial);}}
 auto project=[&](bool upper,U i,U a,U len){++rows;U p=r.primes[i];std::vector<U> save;U c=qcount(r,T,E,z,a,2*p,len,upper?first:i,upper?i:first,!semi,arm,nullptr,&save);if(upper)cp+=c;else cm+=c;if(!c){++retired;return;}
  RankMask k(std::move(save),len,setup);assert(k.pre.back()==c);U offset=(a-L)/2,last=offset+(len-1)*p;
  for(U wi=0;wi<widths.size();++wi){U w=widths[wi],t0=offset/w,t1=last/w;for(U j=t0;j<=t1;++j){++clips;U lo=j*w,hi=std::min(n,lo+w);U f=lo<=offset?0:std::min(len,ceildiv(lo-offset,p));U h=hi<=offset?0:std::min(len,ceildiv(hi-offset,p));assert(h>=f);if(f==h){++empty;continue;}one+=h-f==1;multi+=h-f>1;U count=k.rank(h,calls,partial)-k.rank(f,calls,partial);if(!count)continue;++positive;onePaid+=count==1;multiPaid+=count>1;auto &cell=cells[wi][j];if(upper)cell.b+=count;else cell.a+=count;if(count>=2){if(upper)cell.sb+=count;else cell.sa+=count;}else ++strictHitsSkipped;}}
 };
 for(U i=first;i<r.pi0[exact_iroot(H,2)];++i){U p=r.primes[i],a=0,len=qlen(std::max(L,p*p),H,p,0,a);if(len)project(false,i,a,len);}
 for(U i=first;i<r.pi0[exact_iroot(E-L,2)];++i){U p=r.primes[i],a=0,len=qlen(L,std::min(H,E-p*p),p,E%p,a);if(len)project(true,i,a,len);}
 M results;for(U wi=0;wi<widths.size();++wi){U sumv=0,suma=0,sumb=0,lb=0,strict=0,eligible=0,pos=0,strictpos=0;for(const Cell&c:cells[wi]){sumv+=c.v;suma+=c.a;sumb+=c.b;assert(c.a<=c.v&&c.b<=c.v);if(c.v<2)continue;++eligible;U cr=sub0(c.a+c.b,c.v),cs=sub0(c.sa+c.sb,c.v);lb+=cr;strict+=cs;pos+=cr>0;strictpos+=cs>0;}assert(sumv==V&&suma==cm&&sumb==cp&&strict<=lb);std::string w=std::to_string(widths[wi]);results["credit_odd_slots_"+w]=lb;results["strict_multi_hit_source_credit_"+w]=strict;results["eligible_cells_"+w]=eligible;results["positive_cells_"+w]=pos;results["strict_positive_cells_"+w]=strictpos;}
 M metrics={{"E",E},{"z",z},{"V",V},{"minus_owner_union",cm},{"plus_owner_union",cp},{"paired_source_visits",0},{"physical_composite_bitmap_entries",0},{"extracted_destination_addresses",0},{"target_label_queries",0}};M ops={{"quotient_rank_prefix_entries",setup},{"rank_endpoint_calls",calls},{"partial_word_popcounts",partial},{"source_rows",rows},{"zero_mass_source_rows_retired",retired},{"cell_source_clip_visits",clips},{"empty_cell_source_clips",empty},{"support_one_cell_source_clips",one},{"multi_slot_cell_source_clips",multi},{"positive_cell_source_clips",positive},{"one_hit_cell_source_clips",onePaid},{"multi_hit_cell_source_clips",multiPaid},{"strict_single_hit_debits_discarded",strictHitsSkipped}};
 std::cout<<"{\"metrics\":";obj(metrics);std::cout<<",\"tile_pigeonhole\":";obj(results);std::cout<<",\"operations\":";obj(ops);std::cout<<",\"carrier_mask_operations\":";obj(head.data());std::cout<<",\"arm_mask_operations\":";obj(arm.data());std::cout<<",\"table_operations\":";obj(T.ops);std::cout<<",\"bank_setup\":";obj(r.setup);std::cout<<"}\n";
}
int main(int argc,char**argv){assert(argc>=4);std::string mode=argv[1];U n=std::stoull(argv[2]);if(mode=="wide"){assert(argc==5);wide77(n,std::stoi(argv[3]),std::stoi(argv[4])!=0);}else if(mode=="wideraw"){assert(argc==5);wide77(n,std::stoi(argv[3]),true,false);}else if(mode=="gold"){assert(argc==5);gold77(n,std::stoull(argv[3]),std::stoull(argv[4]));}else if(mode=="ranktile"){assert(argc==5);ranktile77(n,std::stoull(argv[3]));}else if(mode=="packed"){assert(argc==5);packed77(n,std::stoull(argv[3]),std::stoull(argv[4]));}else return 2;}
