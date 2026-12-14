// Round 7.5.1: additive experiments; original code separately preserved.
#define main baseline_main
#include "r75_carrier_generalized.inc"
#undef main
// exact periodic rank over a sorted set of residues in [0,W); zero residue
// allowed by implementation, but all receivers here have unit residues only.
struct Period {
 U W;std::vector<U> a;M* ops;Period(U w,M& o):W(w),ops(&o){}
 U upto(U x)const{(*ops)["period_rank_queries"]++;U l=0,h=a.size(),r=x%W;U n=0;while(l<h){U m=l+(h-l)/2;n++;if(a[m]<=r)l=m+1;else h=m;}(*ops)["period_rank_comparisons"]+=n;return x/W*a.size()+l;}
 U count(U l,U h)const{if(l>h)return 0;assert(l>=1);return upto(h)-upto(l-1);}
 U at(U i)const{assert(i>=1&&!a.empty());(*ops)["period_select_queries"]++;return ((i-1)/a.size())*W+a[(i-1)%a.size()];}
};
static void arr(const std::vector<U>&v){std::cout<<"[";for(size_t i=0;i<v.size();i++){if(i)std::cout<<",";std::cout<<v[i];}std::cout<<"]";}
static U posdiff(U A,U d,U r){return 1+(d+A-1-r)%A;}
static U clampdiff(U a,U b){return a>b?a-b:0;}
// Explicit first-cell square-onset source proof (no destination label query).
static U seed_count(const Rank&r,U l,U h,M&ops){ // explicit finite seed witness, no target scans
 for(U p:{3ULL,11ULL,23ULL,31ULL,41ULL,53ULL,61ULL}){ops["seed_witness_placements"]++;if(p<l||p>h)continue;for(U q:r.primes){if(q*q>p)break;ops["seed_witness_proper_source_tests"]++;assert(p%q!=0);}return 1;}return 0;}
static Period wheel(Rank&r,U A,M&ops){Period w(A,ops);std::vector<U> divs;for(U q:r.primes){if(q>A)break;if(A%q==0)divs.push_back(q);}for(U x=1;x<A;x++){bool good=true;for(U q:divs){ops["wheel_setup_phase_tests"]++;if(x%q==0){good=false;break;}}if(good)w.a.push_back(x);}return w;}
// Two-tier symbolic count on full aligned frames. Sum exact source-hit
// cardinalities in the unit wheel, then pay only disjoint-pair collision credit.
// For each destination, k disjoint pairs require >=2k hits, hence k <= m-1.
static std::array<U,4> symbolic(Rank&r,const Period&w,U L,U H,M&ops){U R=w.count(L,H),raw=0,credit=0,prev=0;for(U q:r.primes){if(q*q>H)break;if(w.W%q==0)continue;ops["symbolic_source_rows"]++;U lo=std::max(q,ceildiv(L,q)),hi=H/q;raw+=w.count(lo,hi);if(prev){U d=prev*q;U a=std::max({ceildiv(L,d),ceildiv(q*q,d),U(1)}),b=H/d;credit+=w.count(a,b);ops["symbolic_disjoint_pair_rows"]++;prev=0;}else prev=q;}
 assert(raw>=credit);U cap=std::min(R,raw-credit);return {R,raw,credit,R-cap};}
static void stagger(U A,U count){assert(A%30==0&&A%3==0&&count>=258);Rank r;r.start(exact_iroot(A*count+A-1,2),7);M ops,head,m;U B=A/3;std::vector<U> cells,cr,cc;U ncell=3*count+2;
 for(U i=0;i<ncell;i++){U L=i*B,H=L+B-1;if(L<64){U v=seed_count(r,L,H,ops);cells.push_back(v);cr.push_back(v);cc.push_back(0);m["explicit_seed_cells"]++;continue;}
  U z=std::min(exact_iroot(H,2),std::max({U(7),exact_iroot(H,4),std::min<U>(B/2+1,exact_iroot(L,2)/2)}));assert(z>=exact_iroot(H,4)&&L>z);U R=0,C=0;for(U l=L;l<=H;){U h=std::min(H,l+2*z+1); // use square cutoff of actual subcell; z can exceed its sqrt by one in very early cells
   U zz=std::min(z,exact_iroot(h,2));assert(zz>=7&&zz>=exact_iroot(h,4)&&h-l<=2*zz+1);Carrier c(r,l,h,A,zz);R+=c.slots.size();sumops(head,c.work);m["ordinal_subcells"]++;r.ops.clear();Cut cut(r,c,std::min<U>(43,zz),4,true);U cap=std::min<U>(c.slots.size(),cut.run());sumops(ops,r.ops);if(cap==c.slots.size()&&cap&&zz>43){r.ops.clear();Cut cut2(r,c,std::min<U>(127,zz),4,true);cap=std::min(cap,cut2.run());sumops(ops,r.ops);m["adaptive_cells"]++;}C+=cap;l=h+1;}
  assert(R>=C);cells.push_back(R-C);cr.push_back(R);cc.push_back(C);
 }
 std::vector<U> floors,prefix(3,count),minimum(3,UINT64_MAX),live(3,0),cert_starts,fallback;
 for(U j=0;j<count;j++)for(U a=0;a<3;a++){U i=3*j+a,f=cells[i]+cells[i+1]+cells[i+2];
  if(!f&&j>0){U L=i*B,H=L+A-1,z=std::min(exact_iroot(H,2),std::max({U(7),A/2+1,2*exact_iroot(H,4)}));
   // Same frame, different decomposition: only a wider prospective head, never a target label.
   for(U attempt=0;attempt<2&&!f;attempt++){if(attempt)z=std::min(2*z,exact_iroot(H,2)/2);if(z>=exact_iroot(H,2)||L<=z||H-L>2*z+1)break;Carrier c(r,L,H,A,z);sumops(head,c.work);r.ops.clear();Cut cut(r,c,std::min<U>(127,z),4,true);U cap=std::min<U>(c.slots.size(),cut.run());sumops(ops,r.ops);U R=c.slots.size();f=R-cap;for(U x:{i,z,R,cap})fallback.push_back(x);m["full_frame_fallback_attempts"]++;m["full_frame_fallback_rescued"]+=f>0;}}

  floors.push_back(f);if(!f&&prefix[a]==count)prefix[a]=j;minimum[a]=std::min(minimum[a],f);live[a]+=f>0;if(f)cert_starts.push_back(i*B);}
 std::set<U> squares;for(U i=0;i<A;i++){squares.insert(i*i%A);ops["square_phase_residue_visits"]++;}U ds=0;for(U x:squares){U v=A;for(U a=0;a<3;a++){v=std::min(v,posdiff(A,a*B,x));ops["square_phase_offset_tests"]++;}ds=std::max(ds,v);}
 U maxgap=0;for(size_t i=1;i<cert_starts.size();i++)maxgap=std::max(maxgap,cert_starts[i]-cert_starts[i-1]);m["A"]=A;m["H_parity"]=A/2;m["frames_per_offset"]=count;m["D_sq"]=ds;m["D_cyclic"]=B;m["square_residues"]=squares.size();m["conditional_legendre_width"]=A+ds;m["conditional_odd_gap_ceiling"]=A+B-2;m["max_certified_start_spacing"]=maxgap;m["finite_internal_gap_ceiling"]=A+maxgap-2;m["target_label_queries"]=0;
 for(U N=A;N*N+A+ds<=A*count;N++){U x=N*N,v=A,k=0;for(U a=0;a<3;a++){U d=posdiff(A,a*B,x%A);if(d<v){v=d;k=a;}}assert(v<=ds);U j=(x+v-k*B)/A;assert((x+v-k*B)%A==0&&j<count);if(A+v<=2*N+1){m["square_handoffs_checked"]++;m["square_handoffs_certified"]+=floors[3*j+k]>0;}}
 Period w=wheel(r,A,ops);m["phi_A"]=w.a.size();std::vector<U> sym; // pilot only; avoid early seed exceptions, where wheel excludes small primes
 for(U j=1;j<=256;j++)for(U a=0;a<3;a++){U L=j*A+a*B,H=L+A-1;auto f=symbolic(r,w,L,H,ops);for(U x:f)sym.push_back(x);m["symbolic_frames"]++;m["symbolic_positive"]+=f[3]>0;m["symbolic_credit_sum"]+=f[2];m["symbolic_rescued_by_credit"]+=f[1]>=f[0]&&f[3]>0;}
 std::cout<<"{\"metrics\":";obj(m);std::cout<<",\"setup\":";obj(r.setup);std::cout<<",\"operations\":";obj(ops);std::cout<<",\"head\":";obj(head);std::cout<<",\"offsets\":";arr({0,B,2*B});std::cout<<",\"prefix\":";arr(prefix);std::cout<<",\"minimum\":";arr(minimum);std::cout<<",\"positive\":";arr(live);std::cout<<",\"cell_floors\":";arr(cells);std::cout<<",\"cell_R\":";arr(cr);std::cout<<",\"cell_caps\":";arr(cc);std::cout<<",\"fallback_flat_i_z_R_cap\":";arr(fallback);std::cout<<",\"floors\":";arr(floors);std::cout<<",\"symbolic_flat_R_raw_credit_floor\":";arr(sym);std::cout<<"}\n";
}
// Source-only periodic rough count: cofactor addresses, not destination labels.
struct Rough {
 const Rank&r;Period w;U z;M&ops;Rough(const Rank&rr,U zz,M&o):r(rr),w(rr.periods[7],o),z(zz),ops(o){w.a=r.units7;}
 bool clear(U x,U&tests)const{for(U q:r.primes){if(q<=17)continue;if(q>z)break;tests++;if(x%q==0)return false;}return true;}
 U count(U l,U h){if(l>h)return 0;U b=w.upto(l-1),e=w.upto(h),n=0,tests=0;ops["rough_interval_queries"]++;ops["cofactor_rough_slots"]+=e-b;for(U i=b+1;i<=e;i++)n+=clear(w.at(i),tests);ops["cofactor_head_phase_tests"]+=tests;return n;}
};
static void wide(U N){U L=N*N+1,H=N*N+2*N,z=4*exact_iroot(N,2)+1,b=exact_iroot(N*N*N,4);Rank r;r.start(N,7);M ops,m;Rough rough(r,z,ops);U R=rough.count(L,H),raw=0,low=0,high=0;std::vector<U> selected;for(U q:r.primes){if(q<=z)continue;ops["raw_divisor_source_rows"]++;U n=rough.count(ceildiv(L,q),H/q);raw+=n;if(q<=b){low+=n;if(selected.size()<128)selected.push_back(q);}else high+=n;}
 // Disjoint source pairs are sufficient credit; no destination product formed.
 U credit=0;for(size_t i=1;i<selected.size();i+=2){U d=selected[i-1]*selected[i];credit+=rough.count(ceildiv(L,d),H/d);ops["multiplicity_disjoint_pair_rows"]++;}U cross_credit=0;std::vector<U> ls,hs;for(U q:r.primes){if(q>z&&q<=b&&ls.size()<128+32){ls.push_back(q);}if(q>b&&hs.size()<32)hs.push_back(q);}for(size_t i=128;i<ls.size()&&i-128<hs.size();i++){U d=ls[i]*hs[i-128];cross_credit+=rough.count(ceildiv(L,d),H/d);ops["cross_band_disjoint_pair_rows"]++;}assert(raw>=credit+cross_credit);U cap=std::min(R,raw-credit-cross_credit);
 // #P38-PF01 exact inequalities on floor thresholds. The lower bound for a
 // third head-rough factor uses z+1, and curved primes are >=b+1.
 assert(U128(z+1)*(b+1)*(b+1)>H);assert(U128(b+1)*(b+1)*(b+1)>H);assert(U128(z+1)*(z+1)*(z+1)*(z+1)>H);
 m={{"N",N},{"L",L},{"U",H},{"z",z},{"curved_floor",b},{"R",R},{"raw_divisor_hits",raw},{"raw_subcurved_hits",low},{"raw_curved_hits",high},{"within_curved_multiplicity_upper",0},{"disjoint_pair_credit",credit},{"cross_band_disjoint_pair_credit",cross_credit},{"cap",cap},{"floor",R-cap},{"no_credit_floor",clampdiff(R,raw)},{"target_label_queries",0},{"selected_low_sources",selected.size()}};std::cout<<"{\"metrics\":";obj(m);std::cout<<",\"operations\":";obj(ops);std::cout<<",\"setup\":";obj(r.setup);std::cout<<"}\n";
}
// Periodic coupled M3. W7 own-mask, W4 reflected phase, then exact remaining
// head rows on a selected periodic sub-lane; no target-label reads.
static void periodic_m3(U E,U z,bool sparse){U L=lo_odd(z+1),H=E/2-1;H-=H%2==0;Rank r;r.start(exact_iroot(E,2),7);M ops,m;U W=r.periods[7],phi=r.totients[7],k=4;Period bilateral(W,ops);U tests=0;
 for(U a:r.units7){bool ok=true;for(int i=0;i<7;i++){U q=r.primes[i];tests++;if((E%q+q-a%q)%q==0){ok=false;break;}}if(ok)bilateral.a.push_back(a);}ops["bilateral_wheel_build_tests"]=tests;U before=bilateral.count(L,H),V=0,headtests=0;std::vector<U> heads;for(U q:r.primes){if(q>z)break;if(q>17)heads.push_back(q);}auto tail_clear=[&](U x,U&c){for(U q:heads){c++;if(x%q==0||(E%q+q-x%q)%q==0)return false;}return true;};for(U i=bilateral.upto(L-1)+1,e=bilateral.upto(H);i<=e;i++)V+=tail_clear(bilateral.at(i),headtests);ops["bilateral_tail_head_tests"]=headtests;ops["bilateral_period_slots"]=before;
 std::map<U,Period> phases;std::map<U,U> supplies;auto period_for=[&](U d)->Period&{U key=d%210;auto it=phases.find(key);if(it!=phases.end()){ops["phase_table_cache_hits"]++;return it->second;}Period p(W,ops);U n=0;for(U a:r.units7){bool ok=true;for(int i=1;i<4;i++){U q=r.primes[i];n++;if((key%q)*(a%q)%q==E%q){ok=false;break;}}if(ok)p.a.push_back(a);}ops["cofactor_phase_build_tests"]+=n;ops["cofactor_phase_table_entries"]+=p.a.size();return phases.emplace(key,std::move(p)).first->second;};
 std::map<U,std::array<uint8_t,210>> small_phases;
 std::map<std::pair<U,U>,uint8_t> bin_masks;
 auto sparse_mask=[&](U d,U bid)->uint8_t{U dk=d%210,bk=bid%(phi/k);auto key=std::make_pair(dk,bk);auto it=bin_masks.find(key);if(it!=bin_masks.end()){ops["sparse_bin_mask_cache_hits"]++;return it->second;}auto jt=small_phases.find(dk);if(jt==small_phases.end()){std::array<uint8_t,210> mask{};for(U g=1;g<210;g++){bool ok=true;for(int j=1;j<4;j++){U q=r.primes[j];ops["small_phase_build_tests"]++;if((dk%q)*(g%q)%q==E%q){ok=false;break;}}mask[g]=ok;ops["small_phase_table_entries"]++;}jt=small_phases.emplace(dk,mask).first;}uint8_t out=0;for(U i=0;i<k;i++){ops["sparse_bin_phase_reads"]++;if(jt->second[r.units7[bk*k+i]%210])out|=uint8_t(1U<<i);}bin_masks.emplace(key,out);return out;};
 auto select=[&](U i){ops["own_ordinal_select"]++;return ((i-1)/phi)*W+r.units7[(i-1)%phi];};auto supply=[&](U bid){auto it=supplies.find(bid);if(it!=supplies.end()){ops["supply_cache_hits"]++;return it->second;}U l=select(bid*k+1),h=select((bid+1)*k);U n=r.group_supply(std::max<U>(18,l),h);assert(n<=k);supplies[bid]=n;return n;};
 auto arm=[&](U l,U h,std::string name){U cap=0,pre=0;auto project=[&](U d,U gfloor){U gl=std::max(gfloor,ceildiv(l,d)),gh=h/d;if(gl>gh)return;ops["denominator_projections"]++;Period*p=sparse?nullptr:&period_for(d);U f=r.phi_periodic(gl-1,7),e=r.phi_periodic(gh,7);ops["own_period_rank"]+=2;if(f==e)return;for(U bid=f/k;bid<=(e-1)/k;bid++){ops["bin_visits"]++;U test=0,ncand=0,good=0;
    auto check=[&](U g){bool ok=true;for(U q:r.primes){if(q<=7)continue;if(q>z)break;test++;if(g%q==0||(d%q)*(g%q)%q==E%q){ok=false;break;}}good+=ok;};
    if(sparse){uint8_t mask=sparse_mask(d,bid);U a=std::max(f+1,bid*k+1),b=std::min(e,(bid+1)*k);for(U i=a;i<=b;i++){ops["sparse_clip_lane_tests"]++;if(mask&(1U<<(i-bid*k-1))){ncand++;check(select(i));}}}
    else{U a=std::max(gl,select(bid*k+1)),b=std::min(gh,select((bid+1)*k));U first=p->upto(a-1),last=p->upto(b);ncand=last-first;for(U i=first+1;i<=last;i++)check(p->at(i));}
    ops["coupled_candidate_slots"]+=ncand;ops["remaining_head_tests"]+=test;if(!ncand)continue;U n=supply(bid);pre+=std::min(n,ncand);cap+=std::min(n,good);}};
 U a=r.pi0[z],b=r.pi0[exact_iroot(h,2)],c=r.pi0[exact_iroot(h,3)];for(U i=a;i<b;i++){U q=r.primes[i];ops["lpf_visits"]++;project(q,q);if(i<c){U end=r.pi0[exact_iroot(h/q,2)];for(U j=i;j<end;j++){ops["middle_visits"]++;project(q*(U)r.primes[j],r.primes[j]);}}}m[name+"_periodic_only_cap"]=pre;m[name+"_reflected_cap"]=cap;return cap;};
 U cm=arm(L,H,"minus"),cp=arm(E-H,E-L,"plus");
 // Compulsory overlap via first 32 tail sources per arm. CRT quotient carried
 // explicitly, proper square onset enforced; union of physical radius slots.
 std::vector<U> qs;for(U q:r.primes)if(q>z&&q*q<=H&&qs.size()<32)qs.push_back(q);std::set<U> overlap;U hit=0,ct=0;for(U p:qs)for(U q:qs){ops["overlap_source_pairs"]++;U a=std::max(L,p*p),b=std::min(H,E-q*q);if(a>b)continue;U mod,res;if(p==q){if(E%p)continue;mod=p;res=0;}else{mod=p*q;res=p*((E%q)*inverse_prime(p,q,ops)%q);}U x=a+(res+mod-a%mod)%mod;if(x%2==0)x+=mod;for(;x<=b;x+=2*mod){ops["overlap_quotient_slots"]++;assert(x%p==0&&(E-x)%q==0&&x>=p*p&&E-x>=q*q);ops["overlap_wheel_membership_queries"]++;if(bilateral.count(x,x)==0)continue;if(!tail_clear(x,ct))continue;hit++;overlap.insert(x);}}
 ops["overlap_tail_head_tests"]=ct;m["E"]=E;m["z"]=z;m["V"]=V;m["W7_bilateral_units"]=bilateral.a.size();m["W7_bilateral_before_tail"]=before;m["phase_table_count"]=phases.size();m["sparse_mode"]=sparse;m["sparse_phase_table_count"]=small_phases.size();m["sparse_bin_mask_entries"]=bin_masks.size();m["distinct_group_supplies"]=supplies.size();m["overlap_sources"]=qs.size();m["overlap_hit_multiplicity"]=hit;m["overlap_credit"]=overlap.size();m["overlap_duplicate_hits"]=hit-overlap.size();m["zero_credit_floor"]=clampdiff(V,cm+cp);m["certified_floor"]=clampdiff(V+overlap.size(),cm+cp);m["target_label_queries"]=0;assert(overlap.size()<=std::min(cm,cp));std::cout<<"{\"metrics\":";obj(m);std::cout<<",\"setup\":";obj(r.setup);std::cout<<",\"operations\":";obj(ops);std::cout<<",\"source_group_operations\":";obj(r.ops);std::cout<<",\"overlap_addresses\":";arr(std::vector<U>(overlap.begin(),overlap.end()));std::cout<<"}\n";
}
int main(int argc,char**argv){assert(argc>=3);std::string mode=argv[1];U n=std::stoull(argv[2]);if(mode=="wide")wide(n);else if(mode=="stagger"){assert(argc==4);stagger(n,std::stoull(argv[3]));}else if(mode=="m3"||mode=="m3mask"){assert(argc==4);periodic_m3(n,std::stoull(argv[3]),mode=="m3mask");}else return 2;return 0;}
