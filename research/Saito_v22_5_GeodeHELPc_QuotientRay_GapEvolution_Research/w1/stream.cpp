// Count first simultaneous proper-product waves with a bounded physical working set.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <deque>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U=std::uint64_t;
using Word=std::uint64_t;
using Wave=std::uint16_t;  // Values are waves, never physical addresses.
constexpr U stages=6, maxGap=1854;
constexpr U segmentOdds=U(1)<<18;
constexpr Wave unseen=std::numeric_limits<Wave>::max();
using Vec=std::vector<U>;

U isqrt(U x) {
    U lo=0, hi=std::min<U>(x,0xffffffffULL);
    while(lo<hi){U mid=lo+(hi-lo+1)/2;if(mid<=x/mid)lo=mid;else hi=mid-1;}
    return lo;
}

Vec source_prefix(U top) {
    std::vector<bool> struck(top+1);
    Vec out;
    for(U n=2;n<=top;++n)if(!struck[n]){
        out.push_back(n);
        if(n<=top/n)for(U i=n*n;i<=top;i+=n)struck[i]=true;
    }
    // Independent trial generation checks the entire square-cutoff prefix.
    Vec ck;
    for(U n=2;n<=top;++n){
        bool ok=true;
        for(U p:ck){if(p>n/p)break;if(n%p==0){ok=false;break;}}
        if(ok)ck.push_back(n);
    }
    if(ck!=out)throw std::logic_error("square source prefix");
    return out;
}

struct Bank{
    U head,W=1,M,phi=0,padded=0;
    Vec primes,r;
    std::array<std::vector<Wave>,stages> onset;
    std::array<std::vector<Word>,stages> seen;
    std::array<U,stages> writes{};
    U blocks=0,unitReads=0,rawDebits=0;
    Bank(U h,U m):head(h),M(m) {
        for(U p:source_prefix(head))W*=p;
        if(W<=maxGap || M>=unseen) throw std::invalid_argument("range");
        std::vector<bool> good(W/2,true);
        for(U p:source_prefix(head))if(p>2)for(U j=p/2;j<good.size();j+=p)good[j]=false;
        for(U i=0;i<good.size();++i)if(good[i])r.push_back(2*i+1);
        phi=r.size(); if(phi%64)throw std::logic_error("word alignment");
        // A full extra source wave is unnecessary: 64 lookahead unit slots suffice.
        padded=phi+64;
        for(U i=0;i<2048 && i<phi;++i)r.push_back(W+r[i]);
        const U last=M*W+r[63];primes=source_prefix(isqrt(last));
        for(U j=0;j<stages;++j){onset[j].assign(phi,unseen);seen[j].resize(phi/64);}
    }
    void stream() {
        std::vector<unsigned char> cells(segmentOdds);
        std::vector<Word> bits(padded/64);
        // Carry the next proper multiple between physical segments within a wave.
        Vec next(primes.size());
        auto epoch=std::clock();
        for(U t=0;t<M;++t){
            const U base=t*W, first=base+1,last=base+r[padded-1];
            for(U j=0;j<primes.size();++j){
                U p=primes[j];U n=std::max(p*p,((first+p-1)/p)*p);
                if(!(n%2))n+=p;
                next[j]=n;
            }
            std::fill(bits.begin(),bits.end(),0);
            U pos=0;Word pack=0;
            for(U l=first;l<=last;l+=2*segmentOdds){
                U u=std::min(last,l+2*(segmentOdds-1)),len=(u-l)/2+1;
                std::fill_n(cells.begin(),len,0);
                for(U j=0;j<primes.size();++j){
                    U p=primes[j];if(p<=head)continue;if(p*p>u)break;
                    U n=next[j];
                    if(n<=u){
                        U i=(n-l)/2;U stop=(len-1-i)/p+1;rawDebits+=stop;
                        for(;i<len;i+=p)cells[i]=1;
                        next[j]=l+2*i;
                    }
                }
                const U rel=u-base;
                while(pos<padded && r[pos]<=rel){
                    U i=(base+r[pos]-l)/2;
                    pack|=Word(cells[i])<<(pos%64);
                    if((pos%64)==63){bits[pos/64]=pack;pack=0;}
                    ++pos;
                }
                ++blocks;
            }
            if(pos!=padded)throw std::logic_error("incomplete wave");
            unitReads+=pos;
            for(U k=0;k<stages;++k){
                const U shift=U(1)<<k;
                for(U i=0;i<phi/64;++i){
                    Word v=bits[i],fresh=v&~seen[k][i];seen[k][i]|=v;
                    while(fresh){
                        U j=static_cast<U>(__builtin_ctzll(fresh));
                        onset[k][64*i+j]=static_cast<Wave>(t);
                        fresh &= fresh-1; ++writes[k];
                    }
                    if(k+1<stages)bits[i]=v&((v>>shift)|(bits[i+1]<<(64-shift)));
                }
                if(k+1<stages)bits.back() &= bits.back()>>shift;
            }
            if(((t+1)&t)==0)std::cerr<<"wave "<<t+1<<" ticks "<<std::clock()-epoch<<" raw "<<rawDebits<<"\n";
        }
    }
    U focus(U m,U gap,U k) const {
        // Independent fixed-width max deque for one canonical g and K.
        U length=1ULL<<k,j=0,insert=1,best=std::numeric_limits<U>::max();
        std::deque<std::pair<U,U>> q;
        for(U i=0;i<phi;++i) {
            U a=r[i];
            while(r[j]<a+gap)++j;
            if(j-i-1<length)throw std::logic_error("focused width needs more interior units");
            while(insert+length<=j) {
                U wrap=U(insert>=phi),v=std::min<U>(onset[k][insert-wrap*phi],m);
                v=v>wrap?v-wrap:0;
                while(!q.empty()&&q.back().second<=v)q.pop_back();
                q.emplace_back(insert++,v);
            }
            while(!q.empty()&&q.front().first<=i)q.pop_front();
            if(r[j]!=a+gap)continue;
            U t=std::max<U>(q.front().second,a<=head),wr=U(j>=phi);
            U cL=onset[0][i],cR=onset[0][j-wr*phi];
            while((cL<m&&t==cL)||(cR<m&&t+wr==cR))++t;
            best=std::min(best,t*W+a);
        }
        return best;
    }
    void floor(U m,const std::string& dest,bool allStages){
        // Only 32-join stages are needed for extension scoring. Each incorporates every shorter block.
        std::vector<std::array<U,stages>> best(maxGap+1);
        auto exception=source_prefix(head+20);
        for(U g=1;g<=maxGap;++g){
            if(g!=1 && g%2)continue;
            U rstar=1;
            if(g%2==0){
                while(std::gcd(rstar,W)!=1 || std::gcd(rstar+g,W)!=1)rstar+=2;
            }
            best[g].fill(m*W+rstar);
        }
        for(U i=0;exception[i]<=head;++i){
            U g=exception[i+1]-exception[i];
            if(g<=maxGap)best[g].fill(std::min(best[g][0],exception[i]));
        }
        for(U i=0;i<phi;++i){
            U left=r[i],cL=onset[0][i],safe=U(left<=head);
            std::array<U,stages> minimum{};minimum.fill(safe);
            for(U j=i+1;r[j]-left<=maxGap;++j){
                U d=r[j]-left,wrap=U(j>=phi),right=j-wrap*phi,cR=onset[0][right];
                U count=j-i-1,largest=0;
                if(count)largest=std::min<U>(5,63-__builtin_clzll(count));
                // At a fixed length, all sub-blocks contained in this window have been accumulated.
                // Every shorter block extends to a largest one; compare to explicit all-stage max in audits.
                auto score=[&](U lo, U k){
                    if(lo>=m || best[d][k]<=left)return;
                    U t=lo;
                    while((cL<m && cL==t)||(cR<m && cR==t+wrap))++t;
                    best[d][k]=std::min(best[d][k],t*W+left);
                };
                if(allStages){
                    U accumulated=0;
                    for(U k=0;k<stages;++k){
                        accumulated=std::max(accumulated,minimum[k]);score(accumulated,k);
                    }
                }else{
                    score(minimum[largest],5);
                    if(count>=32 && minimum[5]>=m)break;
                }
                for(U k=0;k<stages && (U(1)<<k)<=j-i;++k){
                    U begin=j+1-(U(1)<<k),c=U(begin>=phi);
                    U a=std::min<U>(m,onset[k][begin-c*phi]);
                    minimum[k]=std::max(minimum[k],a>c?a-c:0);
                }
            }
        }
        std::ofstream out(dest+"/W"+std::to_string(W)+"_M"+std::to_string(m)+".csv");
        if(!out)throw std::runtime_error("output");
        out<<"g";for(U k=allStages?0:5;k<stages;++k)out<<",K"<<(U(1)<<k);out<<"\n";
        for(U g=1;g<=maxGap;++g)if(g==1 || !(g%2)){
            out<<g;for(U k=allStages?0:5;k<stages;++k)out<<','<<best[g][k];out<<"\n";
        }
    }
};

int main(int argc,char**argv){
    if(argc<5)throw std::invalid_argument("head maxM outputdir snapshot...");
    U h=std::stoull(argv[1]),m=std::stoull(argv[2]);std::string dest=argv[3];
    U t0=std::clock();Bank bank(h,m);bank.stream();U t1=std::clock();
    std::ofstream sample(dest+"/W"+std::to_string(bank.W)+"_samples.csv");
    sample<<"index,r,k,first_censored_at_M\n";
    for(U i:Vec{0,1,4,9,23,bank.phi/7,bank.phi/2,bank.phi-33,bank.phi-3,bank.phi-1})
        for(U k=0;k<stages;++k)sample<<i<<','<<bank.r[i]<<','<<(1ULL<<k)<<','<<std::min<U>(m,bank.onset[k][i])<<'\n';
    std::ofstream log(dest+"/W"+std::to_string(bank.W)+"_stream.txt");
    log<<bank.phi<<' '<<bank.blocks<<' '<<bank.unitReads<<' '<<bank.rawDebits;
    for(U w:bank.writes)log<<' '<<w;log<<'\n';
    std::cerr<<"stream ticks "<<t1-t0<<" scale "<<CLOCKS_PER_SEC<<"\n";
    for(int i=4;i<argc;++i){
        U n=std::stoull(argv[i]);if(n>m)throw std::invalid_argument("snapshot");
        U t=std::clock();bank.floor(n,dest,h<=17||(h==19&&n==128));
        if(h==19){
            std::ofstream focused(dest+"/focus_M"+std::to_string(n)+".csv");
            focused<<"g,K16,K32\n";
            for(U g:Vec{540,1586})
                focused<<g<<','<<bank.focus(n,g,4)<<','<<bank.focus(n,g,5)<<'\n';
        }
        std::cerr<<"floor "<<n<<" ticks "<<std::clock()-t<<"\n";
    }
}
