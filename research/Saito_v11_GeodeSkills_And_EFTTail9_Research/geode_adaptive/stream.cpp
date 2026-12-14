// Phase-anchored physical streaming with packed states and forward source buckets.
#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <deque>
#include <iostream>
#include <string>
#include <vector>

constexpr unsigned DEPTH=12, STATES=16, BANDS=8;
constexpr Wide SCALE=Wide(1)<<80;
const std::array<U,12> targets={100000,100001,300000,300001,1000000,1000001,3000000,3000001,6000000,6000001,10000000,10000001};
const std::array<U,3> wheels={30030,510510,9699690}, heads={13,17,19}, totals={5760,92160,1658880};

std::string digits(Wide a){if(!a)return "0";std::string out;while(a){out.push_back(char('0'+a%10));a/=10;}std::reverse(out.begin(),out.end());return out;}
template<class A>void nums(const A& a){std::cout<<'[';bool f=true;for(auto x:a){if(!f)std::cout<<',';f=false;std::cout<<x;}std::cout<<']';}
void prices(const std::array<Wide,DEPTH>& a){std::cout<<'[';for(unsigned k=0;k<DEPTH;k++){if(k)std::cout<<',';std::cout<<digits(a[k]);}std::cout<<']';}

struct Cell{
    std::array<U,STATES> q{};std::array<U,3> owner{};
    void add(unsigned state){unsigned r=state<3?(state?1:0):state-1;++q[r];if(r){owner[0]+=r-1;++owner[state==1?2:1];}}
    U count()const{U ans=0;for(U n:q)ans+=n;return ans;}
    U incidences()const{U ans=0;for(unsigned r=0;r<STATES;r++)ans+=r*q[r];return ans;}
    void check()const{assert(incidences()==owner[0]+owner[1]+owner[2]);}
};
void show_cell(const Cell& c){c.check();std::cout<<"{\"evidence_class\":\"complete_census\",\"Q\":";nums(c.q);std::cout<<",\"owner_split\":";nums(c.owner);std::cout<<'}';}

struct Wheel{
    U w,head,phi;std::vector<unsigned> units;std::vector<unsigned char> gap_id,phase;
    std::vector<unsigned> gaps;std::vector<std::array<unsigned,2>> carries;
    Wheel(U ww,U hh,U pp):w(ww),head(hh),phi(pp){
        const std::array<unsigned,8> hp={2,3,5,7,11,13,17,19};
        for(unsigned r=1;r<w;r++){
            bool ok=true;for(unsigned p:hp){if(p>head)break;if(r%p==0){ok=false;break;}}
            if(ok)units.push_back(r);
        }
        assert(units.size()==phi);
        for(unsigned i=0;i<phi;i++){
            unsigned g=i+1<phi?units[i+1]-units[i]:w+units[0]-units[i];
            if(std::find(gaps.begin(),gaps.end(),g)==gaps.end())gaps.push_back(g);
        }
        std::sort(gaps.begin(),gaps.end());assert(gaps.size()<256);
        for(unsigned g:gaps)carries.push_back({(1+g)/6,(5+g)/6});
        for(unsigned i=0;i<phi;i++){
            unsigned g=i+1<phi?units[i+1]-units[i]:w+units[0]-units[i];
            gap_id.push_back(std::lower_bound(gaps.begin(),gaps.end(),g)-gaps.begin());
            assert(units[i]%6==1||units[i]%6==5);phase.push_back(units[i]%6==5);
        }
    }
};

struct BankBand{
    std::array<Wide,DEPTH> low{},high{};std::vector<U> first;std::deque<U> last;U count=0;
    BankBand(){low[0]=high[0]=SCALE;}
    void add(U p){++count;if(first.size()<DEPTH-1)first.push_back(p);last.push_back(p);if(last.size()>DEPTH-1)last.pop_front();
        for(unsigned k=DEPTH-1;k;k--){low[k]+=low[k-1]/p;high[k]+=(high[k-1]+p-1)/p;}}
};
struct Jump{unsigned q,r;};
struct Event{U p,t,x,t6;unsigned index,remp,tile,offset,s1,s5,r1;int next;};

void scan(U n,const Wheel& wheel,const std::vector<U>& primes){
    U lo=n*n+1,hi=n*n+2*n+1,upper=hi-1,width=2*n,seam=n*n+n,w=wheel.w;
    U complete=width/w,residual=width%w,phase=lo%w,origin_wave=lo/w;
    auto bank_it=std::lower_bound(primes.begin(),primes.end(),n);assert(bank_it!=primes.end());
    U bank_max=*bank_it;
    assert(iroot(upper)<=bank_max);assert(n*n<=upper&&(n+1)*(n+1)>upper);
    bool inherited=n==1000000||n==1000001||n==6000000||n==6000001;
    std::array<U,BANDS> edges{};unsigned nb=0,hb=0;for(U x=n;x;x>>=1)++nb;for(U x=wheel.head;x;x>>=1)++hb;
    for(unsigned j=1;j<BANDS;j++)edges[j-1]=U(1)<<(hb+(nb-hb)*j/BANDS);
    edges[BANDS-1]=n;
    BankBand all;std::array<BankBand,BANDS> bands;std::vector<U> first_sources;
    Wide minimal=1;unsigned rank_cap=0;
    for(U p:primes){if(p>n)break;if(p<=wheel.head)continue;all.add(p);
        unsigned b=0;while(p>edges[b])++b;bands[b].add(p);
        if(first_sources.size()<DEPTH){first_sources.push_back(p);if(minimal<=upper){minimal*=p;if(minimal<=upper)++rank_cap;}}
    }
    assert(rank_cap<14&&minimal>upper);
    std::vector<int> slot(w,-1);std::vector<unsigned> offsets;offsets.reserve(wheel.phi);
    U tail_units=0;
    for(unsigned r:wheel.units){unsigned off=r>=phase?r-phase:r+w-phase;slot[off]=offsets.size();offsets.push_back(off);tail_units+=off<residual;}
    std::cout<<"{\"evidence_class\":\"complete_census\",\"N\":"<<n<<",\"W\":"<<w<<",\"head_prime\":"<<wheel.head
        <<",\"phi_W\":"<<wheel.phi<<",\"axis\":\"physical_m\",\"lo\":"<<lo<<",\"hi_exclusive\":"<<hi
        <<",\"pronic_seam\":"<<seam<<",\"prime_bank_max\":"<<bank_max<<",\"active_source_cutoff\":"<<n<<",\"isqrt_max_target\":"<<iroot(upper)
        <<",\"phase_anchor\":"<<lo<<",\"anchor_mod_W\":"<<phase<<",\"full_period_count\":"<<complete
        <<",\"full_period_end\":"<<lo+complete*w<<",\"residual_width\":"<<residual<<",\"full_period_units\":"<<complete*wheel.phi
        <<",\"residual_units\":"<<tail_units<<",\"raw_full_period_discrepancy\":0,\"counter_bytes\":"<<(wheel.phi+1)/2
        <<",\"source_count\":"<<all.count<<",\"rank_product_cap\":"<<rank_cap<<",\"first_forbidden_product\":"<<digits(minimal)
        <<",\"first_source_primes\":";nums(first_sources);
    std::cout<<",\"moving_tail_populated\":"<<(Wide(n)*n>Wide(w)*w*w?"true":"false")
        <<",\"price_scale\":"<<digits(SCALE)<<",\"price_low\":";prices(all.low);std::cout<<",\"price_high\":";prices(all.high);
    std::cout<<",\"product_bands\":[";
    for(unsigned b=0;b<BANDS;b++){if(b)std::cout<<',';const auto& a=bands[b];
        std::cout<<"{\"upper_edge\":"<<edges[b]<<",\"count\":"<<a.count<<",\"first\":";nums(a.first);std::cout<<",\"last\":";nums(a.last);
        std::cout<<",\"low\":";prices(a.low);std::cout<<",\"high\":";prices(a.high);std::cout<<'}';}
    std::cout<<"],\"inherited_histogram\":"<<(inherited?"true":"false");
    if(inherited&&(complete==0||residual==0)){
        std::cout<<",\"new_source_strikes\":0,\"boundary_source_strikes\":0,\"runtime_coordinate_checks\":0,\"phase_rank_cells\":null,\"physical_tile_counts\":[]}";return;
    }
    U scan_start=inherited?lo+complete*w:lo;
    unsigned first_tile=inherited?unsigned(complete):0;
    U tile_count=complete+(residual?1:0),strikes=0,transfers=0,coordinate_checks=0;
    std::vector<int> bucket(tile_count,-1);std::vector<Event> events;std::vector<Jump> jumps;
    events.reserve(all.count);jumps.reserve(all.count*wheel.gaps.size());
    for(U p:primes){if(p>n)break;if(p<=wheel.head)continue;
        U t=std::max(p,(scan_start+p-1)/p),cycle=t/w,rem=t%w;
        auto it=std::lower_bound(wheel.units.begin(),wheel.units.end(),rem);unsigned idx;
        if(it==wheel.units.end()){++cycle;idx=0;}else idx=it-wheel.units.begin();
        t=cycle*w+wheel.units[idx];U x=p*t;if(x>=hi)continue;
        auto first=locate(x,p,6,p);assert(first.rem==0&&first.cof==t&&t>=p);++coordinate_checks;
        U rel=x-lo;unsigned tile=rel/w,offset=rel%w;assert(slot[offset]>=0);
        unsigned r1=p%6,r5=6-r1;assert(r1==1||r1==5);
        int id=events.size();events.push_back({p,t,x,t/6,idx,unsigned(t%p),tile,offset,unsigned(p/6),unsigned((5*p-r5)/6),r1,bucket[tile]});bucket[tile]=id;
        for(unsigned gap:wheel.gaps){U delta=p*gap;jumps.push_back({unsigned(delta/w),unsigned(delta%w)});}
    }
    std::vector<unsigned char> packed((wheel.phi+1)/2);
    std::array<std::array<std::array<Cell,2>,2>,2> cells{};
    std::vector<std::array<U,4>> tile_counts;tile_counts.reserve(tile_count);
    for(unsigned tile=first_tile;tile<tile_count;tile++){
        std::fill(packed.begin(),packed.end(),0);
        while(bucket[tile]>=0){int id=bucket[tile];Event& e=events[id];bucket[tile]=e.next;
            while(e.tile==tile&&e.x<hi){
                unsigned ph=wheel.phase[e.index],s=ph?e.s5:e.s1,r=ph?6-e.r1:e.r1;
                assert(Wide(e.p)*e.t==e.x);
                assert((Wide(e.p)*e.t6+s)*6+r==e.x);
                assert(Wide(e.t6)*6*e.p+Wide(s)*6+r==e.x);
                assert(e.t>=e.p&&e.x==lo+U(e.tile)*w+e.offset);++coordinate_checks;
                U physical_r=phase+e.offset,physical_wave=origin_wave+e.tile;
                if(physical_r>=w){physical_r-=w;++physical_wave;}
                assert(Wide(physical_wave)*w+physical_r==e.x);
                int address=slot[e.offset];assert(address>=0);unsigned shift=(address&1)*4;
                unsigned state=(packed[address>>1]>>shift)&15;
                if(state==0)state=(e.remp==0&&e.t!=e.p)?2:1;else if(state<=2)state=3;else ++state;
                assert(state<16);packed[address>>1]=(packed[address>>1]&~(15u<<shift))|(state<<shift);++strikes;
                unsigned gid=wheel.gap_id[e.index],gap=wheel.gaps[gid];const Jump& jump=jumps[U(id)*wheel.gaps.size()+gid];
                e.x+=e.p*gap;e.t+=gap;e.t6+=wheel.carries[gid][ph];e.remp+=gap;while(e.remp>=e.p)e.remp-=e.p;
                e.offset+=jump.r;e.tile+=jump.q;if(e.offset>=w){e.offset-=w;++e.tile;}
                if(++e.index==wheel.phi)e.index=0;
            }
            if(e.x<hi){assert(e.tile>tile&&e.tile<tile_count);e.next=bucket[e.tile];bucket[e.tile]=id;++transfers;}
        }
        U start=lo+U(tile)*w,span=std::min(w,hi-start),raw=0,inc=0,plus=0,minus=0;
        for(unsigned i=0;i<wheel.phi;i++){unsigned off=offsets[i];if(off>=span)continue;U x=start+off;
            locate(x,w,6,w/6);++coordinate_checks;
            unsigned state=(packed[i>>1]>>((i&1)*4))&15;
            unsigned rank=state<3?(state?1:0):state-1;assert(rank<=rank_cap);
            unsigned half=x>seam,chi=x%4==3,part=tile>=complete;
            cells[part][half][chi].add(state);++raw;inc+=rank;if(chi)++minus;else ++plus;
        }
        if(tile<complete)assert(raw==wheel.phi);else assert(raw==tail_units);
        tile_counts.push_back({raw,inc,plus,minus});
    }
    U total=0,incidences=0;for(const auto& a:cells)for(const auto& b:a)for(const auto& c:b){total+=c.count();incidences+=c.incidences();}
    assert(total==(inherited?tail_units:complete*wheel.phi+tail_units)&&incidences==strikes);
    std::cout<<",\"new_source_strikes\":"<<(inherited?0:strikes)
        <<",\"boundary_source_strikes\":"<<(inherited?strikes:0)<<",\"runtime_coordinate_checks\":"<<coordinate_checks
        <<",\"source_events\":"<<events.size()<<",\"forward_bucket_transfers\":"<<transfers
        <<",\"strike_advance_divisions\":0,\"routing_bytes\":"<<slot.size()*sizeof(int)+offsets.size()*sizeof(unsigned)
        <<",\"event_and_jump_bytes\":"<<events.size()*sizeof(Event)+jumps.size()*sizeof(Jump)
        <<",\"event_and_jump_capacity_bytes\":"<<events.capacity()*sizeof(Event)+jumps.capacity()*sizeof(Jump)
        <<",\"prime_vector_capacity_bytes\":"<<primes.capacity()*sizeof(U)
        <<",\"prime_raster_bytes\":"<<targets.back()+129
        <<",\"immutable_wheel_capacity_bytes\":"<<wheel.units.capacity()*sizeof(unsigned)+wheel.gap_id.capacity()+wheel.phase.capacity()+wheel.gaps.capacity()*sizeof(unsigned)+wheel.carries.capacity()*sizeof(std::array<unsigned,2>)
        <<",\"bucket_head_bytes\":"<<bucket.capacity()*sizeof(int)
        <<",\"phase_rank_cells\":[";
    bool f=true;for(unsigned part=0;part<2;part++)for(unsigned half=0;half<2;half++)for(unsigned chi=0;chi<2;chi++){
        if(!f)std::cout<<',';f=false;std::cout<<"{\"part\":"<<part<<",\"half\":"<<half<<",\"chiral_mod4\":"<<(chi?3:1)<<",\"data\":";show_cell(cells[part][half][chi]);std::cout<<'}';}
    std::cout<<"],\"physical_tile_counts\":[";for(unsigned j=0;j<tile_counts.size();j++){if(j)std::cout<<',';nums(tile_counts[j]);}std::cout<<"]}";
}

int main(int argc,char**argv){
    U maximum=targets.back()+128;std::vector<unsigned char> marked(maximum+1);std::vector<U> primes;
    for(U p=2;p<=maximum;p++)if(!marked[p]){primes.push_back(p);if(p<=maximum/p)for(U j=p*p;j<=maximum;j+=p)marked[j]=1;}
    U only_n=argc>1?std::stoull(argv[1]):0,only_w=argc>2?std::stoull(argv[2]):0;
    std::cout<<"[";bool first=true;
    for(unsigned k=0;k<wheels.size();k++){if(only_w&&only_w!=wheels[k])continue;Wheel wheel(wheels[k],heads[k],totals[k]);
        for(U n:targets){if(only_n&&only_n!=n)continue;if(!first)std::cout<<',';first=false;scan(n,wheel,primes);
            std::cerr<<"Geode physical phase "<<n<<" / "<<wheel.w<<" complete\n";}}
    std::cout<<"]\n";
}
