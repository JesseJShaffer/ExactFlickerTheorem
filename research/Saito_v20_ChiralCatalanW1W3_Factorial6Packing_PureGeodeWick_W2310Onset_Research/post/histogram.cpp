// Square-cutoff least-factor histogram on odd physical-address bits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <omp.h>
using i64=uint64_t;
using wide=__int128_t;
constexpr int wheel=30030;
std::vector<int> prime,unit,gaps;
std::vector<uint64_t> reciprocal;
std::vector<bool> isprime;
std::array<int,wheel> jump{},where{};
i64 interval_units(i64 L,i64 U,int w){
    i64 ans=0;
    for(int r=1;r<=w;r++)if(std::gcd(r,w)==1)ans+=(U+w-r)/w-(L+w-r)/w;
    return ans;
}
// Odd cofactor prime bits. Beyond the cube cutoff a first owner can only
// occur in a two-prime product, and the other prime exceeds N.
std::vector<uint64_t> qbit;
uint64_t qmax=0;
constexpr unsigned BANK_FACTOR=8;
inline uint64_t primes_in_short_window(uint64_t lo,uint64_t hi) {
    // lo < odd q <= hi. The bank is large enough before the call.
    uint64_t a=(lo+1)/2, b=(hi+1)/2;
    if(a==b)return 0;
    size_t i=a>>6, j=(b-1)>>6;
    uint64_t left=~uint64_t(0)<<(a&63);
    uint64_t right=~uint64_t(0)>>(63-((b-1)&63));
    if(i==j)return __builtin_popcountll(qbit[i]&left&right);
    uint64_t ans=__builtin_popcountll(qbit[i]&left)+__builtin_popcountll(qbit[j]&right);
    for(size_t k=i+1;k<j;k++)ans+=__builtin_popcountll(qbit[k]);
    return ans;
}
void init(int n){
    isprime.assign(n+1,true);isprime[0]=isprime[1]=false;
    for(int p=2;p<=n;p++)if(isprime[p]){
        prime.push_back(p);reciprocal.push_back(UINT64_MAX/(unsigned)p+1);
        if(i64(p)*p<=n)for(i64 x=i64(p)*p;x<=n;x+=p)isprime[x]=false;
    }
    qmax=uint64_t(n)*BANK_FACTOR+2*BANK_FACTOR;
    qbit.resize((qmax/2+64)/64);
    constexpr size_t BLOCK=1<<12;
    for(size_t block=0;block<qbit.size();block+=BLOCK) {
        size_t stop=std::min(block+BLOCK,qbit.size());
        std::fill(qbit.begin()+block,qbit.begin()+stop,~uint64_t(0));
        uint64_t lo=block*128+1, hi=stop*128;
        for(int p:prime) {
            if(p==2)continue;
            uint64_t sq=uint64_t(p)*p;
            if(sq>hi)break;
            uint64_t first=std::max(sq,(lo+p-1)/p*p);
            if(!(first&1))first+=p;
            for(uint64_t i=first/2;i<stop*64;i+=p)qbit[i>>6]&=~(uint64_t(1)<<(i&63));
        }
    }
    if(qbit.size())qbit[0]&=~uint64_t(1);
    for(int j=1;j<wheel;j++)if(std::gcd(j,wheel)==1)unit.push_back(j);
    for(size_t j=0;j<unit.size();j++)gaps.push_back((j+1==unit.size()?wheel+1:unit[j+1])-unit[j]);
    size_t k=0;
    for(int j=0;j<wheel;j++){
        while(k<unit.size() && unit[k]<j)k++;
        jump[j]=(k==unit.size()?wheel+1:unit[k])-j;where[j]=k==unit.size()?0:k;
    }
}
struct Row {i64 C=0,S=0,q=0,tail=0,equal=0,bad=0,least=0,plus=0,minus=0;std::vector<std::array<i64,3>> triples;};
bool large_prime(i64 v){
    if(v<(i64)isprime.size())return isprime[v];
    for(int p:prime){if(i64(p)*p>v)return true;if(v%p==0)return false;}
    throw std::runtime_error("factor bank too short");
}
Row histogram(uint64_t n,int w,bool keep_all){
    i64 L=i64(n)*n,U=L+2*n;Row t;
    size_t end=std::upper_bound(prime.begin(),prime.end(),n)-prime.begin();
    uint64_t cube=0, ceiling=n+2;
    while(ceiling-cube>1){
        uint64_t mid=(cube+ceiling)/2;
        if(wide(mid)*mid*mid<=U)cube=mid;else ceiling=mid;
    }
    size_t small=keep_all?end:std::upper_bound(prime.begin(),prime.begin()+end,4*cube+100)-prime.begin();
    std::vector<int> hist(small);
    uint64_t tail_large=0;
    for (i64 x : {L,U}) { for (uint64_t d : {uint64_t(w),n}) if ((x/w)*w+x%w != d*(x/d)+x%d) throw std::runtime_error("endpoint carrier"); }
    if(n<=100){
        for(i64 x=L+1;x<=U;x++)if(std::gcd(x,i64(w))==1)
            for(size_t i=0;i<end;i++)if(x%prime[i]==0){hist[i]++;break;}
    }else{
        std::vector<uint64_t> marked((n+63)/64);
        int mod=w;
        for(size_t i=0;i<6;i++){
            int p=prime[i];if(mod%p==0)continue;
            hist[i]=interval_units(L/p,U/p,mod);mod*=p;
        }
        if(mod!=wheel)throw std::runtime_error("wheel composition");
        size_t high=std::lower_bound(prime.begin(),prime.begin()+end,std::max(cube+1,U/qmax+1))-prime.begin();
        high=std::max(high,size_t(6));
        size_t low_end=std::upper_bound(prime.begin(),prime.begin()+end,cube)-prime.begin();
        low_end=std::max(size_t(6),low_end);
        struct Strike {uint64_t address; unsigned p,slot;};
        std::vector<Strike> rays(low_end);
        for(size_t i=6;i<low_end;i++){
            uint64_t p=prime[i],q=(static_cast<__uint128_t>(L)*reciprocal[i])>>64;
            q+=1-(q*p>L);int r=q%wheel,k=where[r];q+=jump[r];
            if((L/wheel)*wheel+L%wheel!=(L/p)*p+L%p ||
               (U/wheel)*wheel+U%wheel!=(U/p)*p+U%p)throw std::runtime_error("receiver phase");
            rays[i]={(q*p-L-1)/2,unsigned(p),unsigned(k)};
        }
        constexpr uint64_t TILE=1<<19;
        for(uint64_t start=0;start<n;start+=TILE){
            uint64_t stop=std::min(n,start+TILE);
            for(size_t i=6;i<low_end;i++){
                auto &entry=rays[i];
                uint64_t at=entry.address;
                if(at>=stop)continue;
                unsigned p=entry.p,k=entry.slot; int hits=0;
                do{
                    uint64_t mask=uint64_t(1)<<(at&63);
                    auto &word=marked[at>>6];
                    hits+=!(word&mask);word|=mask;
                    at+=uint64_t(p)*(gaps[k]/2);if(++k==unit.size())k=0;
                }while(at<stop);
                hist[i]+=hits;
                entry.address=at;entry.slot=k;
            }
        }
        for(size_t i=low_end;i<high;i++){
            int p=prime[i];i64 q=(static_cast<__uint128_t>(L)*reciprocal[i])>>64;
            q+=1-(q*p>L);int r=q%wheel,k=where[r];q+=jump[r];
            i64 at=(q*p-L-1)/2;const bool low=wide(p)*p*p<=U;
            int hits=0;
            for(auto x : {L,U}) if ((x/wheel)*wheel+x%wheel != (x/p)*p+x%p) throw std::runtime_error("receiver phase");
            if(q*p>U)continue;
            while(at<n){
                uint64_t mask=uint64_t(1)<<(at&63);auto &word=marked[at>>6];
                if(!(word&mask)){hits++;if(low)word|=mask;}
                at+=i64(p)*(gaps[k]/2);if(++k==(int)unit.size())k=0;
            }
            if(i<small)hist[i]=hits;else tail_large+=hits;
        }
        for(size_t i=high;i<end;i++) {
            uint64_t p=prime[i],v=reciprocal[i];
            uint64_t lo=(static_cast<__uint128_t>(L)*v)>>64;
            uint64_t hi=(static_cast<__uint128_t>(U)*v)>>64;
            lo-=lo*p>L;hi-=hi*p>U;
            if(hi>qmax || lo<n || p<=cube)throw std::runtime_error("cofactor bank horizon");
            if((L/wheel)*wheel+L%wheel!=lo*p+(L-lo*p) ||
               (U/wheel)*wheel+U%wheel!=hi*p+(U-hi*p))throw std::runtime_error("receiver phase");
            uint64_t hits=primes_in_short_window(lo,hi);
            if(i<small)hist[i]=hits;else tail_large+=hits;
        }
    }
    for(size_t i=0;i<small;i++){t.C+=hist[i];if(wide(prime[i])*prime[i]*prime[i]>U)t.S+=hist[i];}
    t.C+=tail_large; t.S+=tail_large; t.tail=tail_large;
    if(t.C && 10*t.tail>t.C && !keep_all) return histogram(n,w,true);
    if(!t.C)return t;
    for(int i=int(small)-1;i>=0;i--){
        if(10*(t.tail+hist[i])>t.C){t.q=prime[i];t.equal=hist[i];break;}
        t.tail+=hist[i];
    }
    for(auto i=std::upper_bound(prime.begin(),prime.end(),t.q);i!=prime.end()&&wide(*i)*(*i)*(*i)<=U;i++){
        i64 a=*i;if(w%a==0)continue;
        for(auto j=i;j!=prime.end()&&wide(a)*(*j)*(*j)<=U;j++){
            i64 b=*j,ab=a*b;if(w%b==0)continue;
            for(i64 v=std::max(b,L/ab+1);v<=U/ab;v++){
                if(std::gcd(v,i64(w))!=1)continue;
                bool ok=true;
                if(v<b*b)ok=large_prime(v);
                else for(int p:prime){if(p>=b)break;if(v%p==0){ok=false;break;}}
                if(ok){t.bad++;i64 m=ab*v;t.triples.push_back({a,b,v});(m%4==1?t.plus:t.minus)++;if(!t.least||m<t.least)t.least=m;}
            }
        }
    }
    return t;
}
Row compute(uint64_t n,int w){return histogram(n,w,false);}
std::string run(uint64_t n,int w,int mode,int q){
    std::ostringstream o;
    Row t=compute(n,w);
    o<<t.C<<' '<<t.S<<' '<<t.q<<' '<<t.tail<<' '<<t.equal<<' '<<t.bad<<' '<<t.least<<' '<<t.plus<<' '<<t.minus;for(auto a:t.triples)o<<' '<<a[0]<<' '<<a[1]<<' '<<a[2];return o.str();
}
int main(int argc,char**argv){
    int bank=std::stoi(argv[1]);init(bank);
    int count,threads;while(std::cin>>count>>threads){ omp_set_num_threads(threads);
        std::vector<std::array<int,4>> cells(count);for(auto &x:cells)std::cin>>x[0]>>x[1]>>x[2]>>x[3];
        std::vector<std::string> rows(count);
        #pragma omp parallel for schedule(dynamic)
        for(int i=0;i<count;i++){auto x=cells[i];try{rows[i]=run(x[0],x[1],x[2],x[3]);}catch(std::exception const&e){rows[i]="ERROR "+std::string(e.what());}}
        for(auto const&s:rows)std::cout<<s<<'\n';std::cout.flush();
    }
}
