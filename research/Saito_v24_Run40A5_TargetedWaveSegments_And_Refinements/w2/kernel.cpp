#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <string>
#include <vector>

using N = std::uint64_t;
using Z = __int128_t;
constexpr Z SCALE = Z(1) << 88;
using Screens = std::array<N, 4>;
constexpr std::array<N,3> W = {720,30030,60060};
enum Field { Supply, Inc, Once=5, FakeInc=9, FakeOnce=13, Pure=17, Pair, Square, Triple, NumFields };

std::string decimal(Z n) {
    assert(n>=0);
    std::string s;
    do {s.push_back(char('0'+n%10));n/=10;} while(n);
    std::reverse(s.begin(),s.end());return s;
}
N isqrt(N n) {
    N lo=0,hi=N(1)<<32;
    while(hi-lo>1){N m=(lo+hi)/2;if(m<=n/m)lo=m;else hi=m;}return lo;
}
N cube_floor(N n) {
    N lo=0,hi=N(1)<<22;
    while(hi-lo>1){N m=(lo+hi)/2;if(m<=n/m/m)lo=m;else hi=m;}return lo;
}
struct Bank {
    std::vector<bool> prime;
    std::vector<std::uint32_t> primes;
    explicit Bank(N n):prime(n+1,true){
        prime[0]=prime[1]=false;
        for(N p=2;p<=n;++p)if(prime[p]){
            primes.push_back(p);
            if(p<=n/p)for(N t=p*p;t<=n;t+=p)prime[t]=false;
        }
    }
    N head(N E) const {
        for(N p:primes)if(Z(p)*p*p*p>E)return p;
        std::abort();
    }
};
struct Weight {
    std::array<Z,4> lo{},hi{};
    Weight(N p,N A) {
        assert(p>=A && A>=6);
        N shifted=p-A+6, ch=(p%4==1?4:1); // common factor two on eta=2 cancels in ratios
        std::array<Z,4> den={1,p,Z(p)*p,Z(shifted)*shifted};
        for(int j=0;j<4;++j){
            Z x=SCALE*ch;lo[j]=x/den[j];hi[j]=lo[j]+(x%den[j]!=0);
        }
    }
};
struct Mass {
    N count=0;std::array<Z,4> lo{},hi{};
    void add(const Weight& w,N k=1) {
        count+=k;
        for(int i=0;i<4;++i){lo[i]+=k*w.lo[i];hi[i]+=k*w.hi[i];}
    }
};
struct Bounds {N E,A,y;Screens b;};
Bounds frame(const Bank& s,N E,N A) {
    N y=s.head(E);return {E,A,y,{2*y,3*y,4*y,cube_floor(E)}};
}
void emit(const Bounds& f,const std::string& stage,const std::array<Mass,NumFields>& a) {
    for(int i=0;i<NumFields;++i){
        const auto& m=a[i];
        std::cout<<stage<<" "<<f.E<<" "<<f.A<<" "<<i<<" "<<m.count;
        for(int j=0;j<4;++j)std::cout<<" "<<decimal(m.lo[j])<<" "<<decimal(m.hi[j]);
        std::cout<<"\n";
    }
}
std::vector<std::uint16_t> small_bank(const Bank& bank,N top,N largest_screen) {
    assert(largest_screen<=UINT16_MAX);
    std::vector<std::uint16_t> small((top+2)/2);
    for(N q:bank.primes){if(q==2)continue;if(q>largest_screen)break;
        for(N m=q;m<=top;m+=2*q)if(!small[m/2])small[m/2]=q;
    }
    return small;
}
bool eligible(N t,N q,N B){return q==0||q>B||q==t;}
void mark(std::uint8_t &row,int i) {
    int shift=2*i;assert(((row>>shift)&3)<3);row+=1<<shift;
}
void cap(const Bounds& f,const Bank& bank,const std::vector<std::uint16_t>& small){
    const N E=f.E,A=f.A,y=f.y;
    std::array<Mass,NumFields> stats{};
    std::vector<std::uint8_t> candidates(E/4+2),triple(E/4+2);
    const N nmin=(E+1)/2,nmax=E-A;
    for(N q:bank.primes){
        if(q<=y)continue;if(q*q>=nmax)break;
        N first=std::max(q+1,(nmin+q-1)/q);first+=(first%2==0);
        for(N t=first;t<=nmax/q;t+=2){
            N p=E-q*t;
            if(!bank.prime[p]||t%q==0)continue;
            for(int i=0;i<4;++i)if(eligible(t,small[t/2],f.b[i]))mark(candidates[p/2],i);
        }
    }
    N min_b=*std::min_element(f.b.begin(),f.b.end()),extinct=0;
    assert(min_b>=y);
    std::array<N,4> max_owner{};std::array<bool,4> witnessed{};
    std::array<N,4> last_witness{};
    // Independent F34 extension, fixing the charged simple owner q and then u<=v.
    for(N q:bank.primes){
        if(q<=y)continue;if(q>nmax/((min_b+1)*(min_b+1)))break;
        auto ib=std::upper_bound(bank.primes.begin(),bank.primes.end(),min_b);
        for(;ib!=bank.primes.end();++ib){
            N u=*ib;if(u>nmax/q/u)break;if(q==u)continue;
            N lo=std::max(u,(nmin+q*u-1)/(q*u)),hi=nmax/(q*u);
            auto it=std::lower_bound(ib,bank.primes.end(),lo);
            for(;it!=bank.primes.end()&&*it<=hi;++it){
                N v=*it,p=E-q*u*v;
                if(v==q||q>=u*v||!bank.prime[p])continue;
                if(u>extinct){extinct=u;last_witness={p,q,u,v};}
                for(int i=0;i<4;++i)if(u>f.b[i]){
                    mark(triple[p/2],i);max_owner[i]=std::max(q,max_owner[i]);
                    assert(q<=nmax/((f.b[i]+1)*(f.b[i]+1)));
                    if(!witnessed[i]){
                        std::cout<<"W "<<E<<" "<<A<<" "<<i<<" "<<p<<" "<<q<<" "<<u<<" "<<v<<"\n";witnessed[i]=true;
                    }
                }
            }
        }
    }
    for(N p:bank.primes){
        if(p<A)continue;if(2*p>E)break;
        N n=E-p,head=small[n/2];if(head&&head<=y)continue;
        Weight weight(p,A);stats[Supply].add(weight);
        for(int i=0;i<4;++i){
            int c=(candidates[p/2]>>(2*i))&3, d=(triple[p/2]>>(2*i))&3;
            assert(d==0||d==c);
            if(c){stats[Inc+i].add(weight,c);stats[Once+i].add(weight);}
            if(d){stats[FakeInc+i].add(weight,d);stats[FakeOnce+i].add(weight);}
        }
    }
    std::cout<<"B "<<E<<" "<<A<<" "<<y;for(N b:f.b)std::cout<<" "<<b;
    for(N q:max_owner)std::cout<<" "<<q;
    std::cout<<" "<<extinct;for(N a:last_witness)std::cout<<" "<<a;std::cout<<"\n";
    emit(f,"C",stats);
}
void physical(const Bounds& f,const Bank& bank,const std::vector<std::uint32_t>& lpf) {
    std::array<Mass,NumFields> stats{};N E=f.E,A=f.A;
    std::array<N,12> rails{};std::array<N,4> witness{};
    for(N p:bank.primes){
        if(p<A)continue;if(2*p>E)break;N n=E-p,q=lpf[n/2];
        if(q&&q<=f.y)continue;
        Weight w(p,A);stats[Supply].add(w);
        if(!q){stats[Pair].add(w);continue;}
        N t=n/q;
        if(q==t){stats[Square].add(w);continue;}
        if(!lpf[t/2]){
            stats[Pure].add(w);++rails[n%12];if(!witness[0])witness={p,n,q,t};
            continue;
        }
        stats[Triple].add(w);N u=lpf[t/2],v=t/u;
        assert(q<=u&&u<=v&&!lpf[v/2]&&q*u*v==n);
    }
    std::cout<<"O "<<E<<" "<<A;
    for(N a:witness)std::cout<<" "<<a;
    for(int k:{1,5,7,11})std::cout<<" "<<rails[k];std::cout<<"\n";
    emit(f,"T",stats);
}
void independent_fixed_gpf(const Bounds& f,const Bank& bank) {
    const N E=f.E,A=f.A,nmin=E/2,nmax=E-A;
    std::array<Mass,NumFields> data{};
    for(N t:bank.primes){
        if(t<=f.y)continue;
        if(t>nmax/(f.y+1))break;
        const N lo=std::max(f.y+1,(nmin+t-1)/t),hi=std::min(t-1,nmax/t);
        if(lo>hi)continue;
        auto first=std::lower_bound(bank.primes.begin(),bank.primes.end(),lo);
        auto end=std::upper_bound(first,bank.primes.end(),hi);
        for(auto i=first;i!=end;++i){
            N q=*i,p=E-q*t;
            if(bank.prime[p])data[Pure].add(Weight(p,A));
        }
    }
    emit(f,"F",data);
}
int choose(int a,int k){if(a<k)return 0;int c=1;for(int j=1;j<=k;++j)c=c*(a-j+1)/j;return c;}
int diag(int a,int b) {
    int s=a+b;return 9*(s?-choose(s-1,5):1)+choose(a,2)*choose(b,2)*(s-5);
}
struct Block{int value=0,face22=0;};
std::int64_t rounded_floor(std::int64_t score){return score<=0?0:(score+8)/9;}
void geodes(const Bounds& f,const std::vector<std::uint16_t>& small,const std::vector<std::uint8_t>& rank) {
    N E=f.E,A=f.A;
    for(N width:W){
        std::vector<Block> blocks(E/(2*width)-A/width+1);
        for(N p=A+(A%2==0);p<=E/2;p+=2){
            N n=E-p,head=small[n/2];
            if((head&&head<=f.y)||!eligible(p,small[p/2],f.y))continue;
            int a=rank[p/2],b=rank[n/2];
            assert(a<=3 && b<=3);auto &block=blocks.at(p/width-A/width);
            block.value+=diag(a,b);block.face22+=(a==2&&b==2);
        }
        N winners=0,cert=0,face22=0,lossBlocks=0,positiveBlocks=0;std::int64_t pooled=0;
        for(auto k:blocks){
            assert(k.value+k.face22>=0 && (k.value+k.face22)%9==0);
            N truth=(k.value+k.face22)/9,lower=rounded_floor(k.value);
            assert(lower<=truth);winners+=truth;cert+=lower;face22+=k.face22;pooled+=k.value;
            lossBlocks+=(lower<truth);positiveBlocks+=(truth>0);
        }
        std::cout<<"G "<<E<<" "<<A<<" "<<width<<" "<<blocks.size()<<" "<<positiveBlocks<<" "
                 <<lossBlocks<<" "<<pooled<<" "<<face22<<" "<<rounded_floor(pooled)<<" "<<cert<<" "<<winners<<"\n";
    }
}
void controls() {
    N p=257,q=65537;
    std::array<std::uint16_t,2> small={0,static_cast<std::uint16_t>(p)};
    std::array<std::uint32_t,2> lpf={0,static_cast<std::uint32_t>(q)};
    assert(!eligible(p*p,small[1],p));
    assert(eligible(p*p,small[1],127) && !eligible(p*p,static_cast<std::uint8_t>(p),127));
    assert(isqrt(q*q)==lpf[1]&&q*q/lpf[1]==q&&static_cast<std::uint16_t>(q)!=q);
    assert(diag(3,3)==0);
    for(int a=0;a<=3;++a)for(int b=0;b<=3;++b)assert(diag(a,b)+(a==2&&b==2)==9*(a==0&&b==0));
}
int main(int argc,char**argv) {
    if(argc<4||(argc-2)%2)return 2;
    controls();std::string stage=argv[1];N top=0;
    for(int i=2;i<argc;i+=2)top=std::max<N>(top,std::stoull(argv[i]));
    if(top/2+1>UINT32_MAX){std::cerr << "lower-source addresses exceed stored prime index width\n";return 3;}
    Bank source(top/2+1);N ymax=source.head(top),largest=std::max(4*ymax,cube_floor(top));
    assert(2*ymax<=UINT16_MAX && isqrt(top)<=UINT32_MAX);
    assert(largest<=UINT16_MAX);
    std::vector<std::uint16_t> small;std::vector<std::uint32_t> lpf;std::vector<std::uint8_t> rank;
    if(stage=="cap"||stage=="geode")small=small_bank(source,top,largest);
    if(!small.empty() && largest>=257 && top>=257*257){assert(small[(257*257)/2]==257);}
    if(stage=="open")lpf.resize((top+2)/2);
    if(stage=="geode")rank.resize((top+2)/2);
    if(stage=="open"||stage=="geode")for(N q:source.primes){
        if(q==2)continue;if(q*q>top)break;
        if(stage=="open"){for(N m=q*q;m<=top;m+=2*q)if(!lpf[m/2])lpf[m/2]=q;}
        else{for(N m=q*q;m<=top;m+=2*q)++rank[m/2];}
    }
    for(int i=2;i<argc;i+=2){
        N E=std::stoull(argv[i]),A=std::stoull(argv[i+1]);
        assert(A%4==0 && E/2>=A);
        Bounds f=frame(source,E,A);
        if(stage=="cap")cap(f,source,small);
        else if(stage=="open")physical(f,source,lpf);
        else if(stage=="geode")geodes(f,small,rank);
        else if(stage=="fixed")independent_fixed_gpf(f,source);
        else return 2;
    }
}
