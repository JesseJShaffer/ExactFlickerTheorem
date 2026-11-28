// Square-onset factor and clipped common-phase histograms, with integer mass sums.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>

namespace {
using I = std::int64_t;
constexpr int C = 19; // N, followed by three populations x two lower lanes x (count,lower mass,upper mass).
constexpr I SCALE = I(1)<<60;
std::vector<int> first, greatest, primes, cutoffs;
std::vector<unsigned char> omega_count, species, category;
int high_bound;

std::vector<int> character_table(int d) {
    int m=std::abs(d), rem=m, signedprod=1;
    std::vector<int> table(m,1);
    for(int p=3;p<=rem;p+=2) {
        if(rem%p) continue;
        rem/=p; assert(rem%p);
        signedprod *= (p%4==1 ? p : -p);
        std::vector<int> leg(p,-1); leg[0]=0;
        for(int j=1;j<=(p-1)/2;j++) leg[I(j)*j%p]=1;
        for(int i=0;i<m;i++) table[i]*=leg[i%p];
        while(rem%2==0) rem/=2;
    }
    int e=d/signedprod;
    if(e!=1) {
        const int v[3][8]={{0,1,0,-1,0,1,0,-1},{0,1,0,-1,0,-1,0,1},{0,1,0,1,0,-1,0,-1}};
        assert(e==-4 || e==8 || e==-8);
        int row=e==-4?0:(e==8?1:2);
        for(int i=0;i<m;i++) table[i]*=v[row][i%8];
    }
    return table;
}
int extra(int p) { return p==3?0:p==5?1:p==7?2:p==13?3:-1; }
using Stats = std::array<I,C>;
struct Event { int addr,index,sign; };
}
extern "C" void twin_init(int bound, const int *cuts, int count) {
    high_bound=bound; cutoffs.assign(cuts,cuts+count);
    int len=(bound+1)/2;
    first.assign(len,0); greatest.assign(len,0);
    omega_count.assign(len,0); species.assign(len,0); category.assign(len,0);
    primes.clear();
    for(int p=3;p<=bound/p;p+=2) {
        if(first[p/2]) continue;
        primes.push_back(p);
        for(int n=p*p;n<=bound;n+=2*p) if(!first[n/2]) first[n/2]=p;
    }
    for(int n=3;n<=bound;n+=2) {
        int i=n/2;
        if(!first[i]) first[i]=n;
        const int f=first[i], k=n/f;
        assert(k*f==n && n==210*(n/210)+(n%210));
        greatest[i]=(k==1)?f:greatest[k/2];
        omega_count[i]=1+omega_count[k/2];
        species[i]=(k==1)?1:((k%f==0 || species[k/2]==0)?0:1+species[k/2]);
        assert(k==1 || (first[k/2]>=f && f<=n/f));
        category[i]=std::upper_bound(cutoffs.begin(),cutoffs.end(),f)-cutoffs.begin()-1;
    }
}
// Raw site-address stream for a SHA-256 commitment, and retained first-owner pulse powers.
extern "C" void twin_grid(int start,int count,int anchor,std::uint32_t* out) {
    for(int i=0;i<count;i++){
        const int n=start+2*i, p=first[n/2], wave=n/anchor, slot=n%anchor;
        int k=n/p, e=1, power=p;
        while(k%p==0){k/=p;power*=p;e++;}
        assert(k*power==n && power<=n && (n==p || p<=n/p));
        const std::uint32_t fields[]={unsigned(n),unsigned(wave),unsigned(slot),unsigned(p),
            unsigned(n/p),unsigned(n%p),unsigned(e),unsigned(power),unsigned(k),unsigned(n%power),
            unsigned(greatest[n/2]),unsigned(omega_count[n/2]),unsigned(species[n/2])};
        assert(anchor*wave+slot==n && p*(n/p)+int(fields[5])==n);
        std::copy(fields,fields+13,out+13*i);
    }
}

// [N,L,U,L-W,CC,W, rough-high-depth, square-strikes, 2 x 8 x 8 ordered chiral species tensor]
extern "C" void twin_facts(int q,int bound,I* result) {
    std::fill(result,result+136+8*2*6,0);
    for(int a=q*q;a+2<bound;a+=2) {
        int i=a/2;
        const int l=species[i],u=species[i+1],lane=(a%4==1?0:1);
        const bool pl=l==1, pu=u==1;
        result[0]++; result[1]+=pl; result[2]+=pu; result[3]+=pl&&!pu;
        result[4]+=!pl&&!pu; result[5]+=pl&&pu;
        result[6]+=(std::min(first[i],first[i+1])>=q && std::max(omega_count[i],omega_count[i+1])>=3);
        result[7]+=(l==0 || u==0);
        assert(l<8 && u<8 && (a+2)%4==4-a%4);
        const int F=2*a+2,A=210,tl=a/A,rl=a%A,tF=F/A,rF=F%A;
        const int borrow=rl>rF;
        assert(tF-tl-borrow==(a+2)/A && rF+A*borrow-rl==(a+2)%A);
        assert(first[i+1]*((a+2)/first[i+1])==a+2);
        result[8+(lane*8+l)*8+u]++;
        const int own=std::min(first[i],first[i+1]);
        const int cond[8]={1,own>13,own>=q,own==3,own==5,own==7,own==11,own==13};
        for(int j=0;j<8;j++)if(cond[j]){
            I* dest=result+136+(j*2+lane)*6;
            dest[0]++; dest[1]+=omega_count[i]>=3; dest[2]+=omega_count[i+1]>=3;
            dest[3]+=(omega_count[i]>=3 && omega_count[i+1]>=3);
            dest[4]+=(omega_count[i]>=4 || omega_count[i+1]>=4);
            dest[5]+=pl && pu;
        }
    }
}
// Each query: lower-coordinate half-open clip and interval of disjoint category indices.
// Statistics use both arms for every row. Lower '+' exchanges with upper '-'.
extern "C" void twin_portfolio(int p, int stride, const int* other, int k, const int* req,
                               int nreq, I* out) {
    std::vector<std::vector<int>> tab;
    for(int i=0;i<k;i++)tab.push_back(character_table(other[i]));
    std::vector<int> leg(p,-1);leg[0]=0;
    for(int j=1;j<=(p-1)/2;j++)leg[I(j)*j%p]=1;
    std::vector<int> phasecode(2*p);
    for(int j=0;j<2*p;j++){
        int x=leg[j%p],y=leg[(j+2)%p];
        phasecode[j]=(!x||!y)?4:((x==-1)*2+(y==-1));
    }
    const int normal=cutoffs.size(), cats=normal, width=p*16;
    std::vector<int> hist(cats*width);
    std::vector<Stats> stats(cats);
    std::vector<Event> events;
    for(int i=0;i<nreq;i++){events.push_back({req[i*4],i,-1});events.push_back({req[i*4+1],i,1});}
    std::sort(events.begin(),events.end(),[](const Event&a,const Event&b){return a.addr<b.addr;});
    const int outwidth=p+C;
    std::fill(out,out+static_cast<std::size_t>(nreq)*outwidth,0);
    // Traverse the frozen odd prefix and its wave tails once. The unit at 1 owns no prime.
    int a=3;
    int r=a%p;
    for(const auto& ev:events){
        for(; a<ev.addr; a+=2){
            int i=a/2,mask=0;
            for(const auto& v:tab){
                const int n=v.size(), j=a%n; assert(n>=3);
                int x=v[j],y=v[j+2<n?j+2:j+2-n];
                if(x && y) mask |= 1<<((x==1)*2+(y==1));
            }
            const bool hit=(mask&(1<<phasecode[r]))!=0;
            const bool win=(first[i]==a && first[i+1]==a+2);
            const int lane=a%4==1?0:1;
            const int owner_category=std::min(category[i],category[i+1]);
            const I lm=SCALE/(I(a)*a), um=SCALE/(I(a+2)*(a+2));
            { const int c=owner_category;
                hist[c*width+r*16+mask]++;
                auto& st=stats[c]; st[0]++;
                for(int g=0;g<3;g++){
                    if((g==1&&!hit)||(g==2&&(!hit||!win)))continue;
                    int j=1+3*(2*g+lane);
                    st[j]++; st[j+1]+=lm; st[j+2]+=um;
                }
            }
            r+=2;if(r>=p)r-=p;
        }
        const int lo=req[4*ev.index+2], hi=req[4*ev.index+3];
        auto* dest=out+static_cast<std::size_t>(ev.index)*outwidth;
        std::vector<int> sums(width);
        for(int c=lo;c<hi;c++){
            for(int j=0;j<width;j++)sums[j]+=hist[c*width+j];
            for(int j=0;j<C;j++)dest[p+j]+=ev.sign*stats[c][j];
        }
        std::vector<std::array<int,5>> match(p);
        for(int j=0;j<p;j++)for(int m=1;m<16;m++)for(int b=0;b<4;b++)
            if(m&(1<<b))match[j][b]+=sums[16*j+m];
        for(int ph=0;ph<p;ph++){
            int val=0, ofs=(ph*stride)%p;
            for(int j=0;j<p;j++)val+=match[j][phasecode[j+ofs]];
            dest[ph]+=ev.sign*val;
        }
    }
}
