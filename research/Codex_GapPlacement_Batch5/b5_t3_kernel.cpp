#include <algorithm>
#include <cstdint>
#include <vector>
using I=std::int64_t;
using U=std::uint32_t;
using B=std::uint8_t;

static I onset(I p,I lo) {
    const I k=std::max(p,(lo+p-1)/p);
    return (p*(k+(k%2==0))-lo)/2;
}

extern "C" I h1_segment(I lo,I hi,I z,I c,I width,I ambient,
    const U* primes,I count,B* out,I* sums) {
    const I size=(hi-lo)/2+1;
    std::fill(out,out+size,0);
    std::vector<U> middle(size);
    I a=1;
    while(a<count && primes[a]<=z) {
        const I p=primes[a++];
        for(I j=onset(p,lo);j<size;j+=p) out[j]=255;
    }
    const I first_mid=a;
    while(a<count && primes[a]<=c) {
        const I p=primes[a];
        const U id=a+1;
        if(id>=65536) return 1;
        for(I j=onset(p,lo);j<size;j+=p) if(out[j]!=255) {
            auto& v=middle[j];
            if(v>>16) return 2;
            v=(v<<16)|id;
        }
        ++a;
    }
    const I min_mid=primes[first_mid];
    I can_dense=a;
    while(can_dense<count && primes[can_dense]<=ambient/min_mid) ++can_dense;
    I dense=0, wide=0;
    for(;a<count && primes[a]<=hi/primes[a];++a) {
        const I p=primes[a];
        const I j0=onset(p,lo);
        if(a<can_dense) {
            const I cutoff=width/p;
            const I high=ambient/p;
            for(I j=j0;j<size;j+=p) if(out[j]!=255) {
                ++out[j];
                const U v=middle[j];
                if(v) {
                    const I q=primes[(v&65535)-1];
                    dense+=q<=cutoff;
                    wide+=q<=high;
                    if(v>>16) {
                        const I r=primes[(v>>16)-1];
                        dense+=r<=cutoff;
                        wide+=r<=high;
                    }
                }
            }
        } else {
            for(I j=j0;j<size;j+=p) if(out[j]!=255) ++out[j];
        }
    }
    I survivors=0,rough=0,single=0,edge=0,raw_a=0,raw_b=0;
    int invalid=0;
    #pragma omp simd reduction(+:survivors,rough,single,edge,raw_a,raw_b) reduction(|:invalid)
    for(I j=0;j<size;++j) {
        const int b=out[j];
        if(b==255) { out[j]=0; continue; }
        const int a=(middle[j]!=0)+(middle[j]>>16!=0);
        const int val=(1-a)*(1-b);
        invalid|=(val<0 || val>1);
        out[j]=val;
        survivors+=val;
        ++rough;
        single+=a+b;
        raw_a+=a;
        raw_b+=b;
        edge+=a*b;
    }
    if(invalid) return 3;
    sums[0]+=survivors;
    sums[1]+=rough;
    sums[2]+=single;
    sums[3]+=edge;
    sums[4]+=dense;
    sums[5]+=wide;
    sums[6]+=raw_a;
    sums[7]+=raw_b;
    return 0;
}

// Independent base: classical odd Eratosthenes, distinct from the
// prospective project's recursive wheel source.
extern "C" I ordinary_base(I limit,U* primes) {
    std::vector<B> v(limit/2+1,1);
    v[0]=0;
    for(I p=3;p*p<=limit;p+=2) if(v[p/2])
        for(I j=p*p/2;j<=limit/2;j+=p) v[j]=0;
    I m=0;
    primes[m++]=2;
    for(I n=3;n<=limit;n+=2) if(v[n/2]) primes[m++]=n;
    return m;
}

extern "C" void classical_segment(I lo,I hi,const U* primes,I count,B* alive) {
    const I n=(hi-lo)/2+1;
    std::fill(alive,alive+n,1);
    if(lo==1) alive[0]=0;
    for(I k=1;k<count;++k) {
        const I p=primes[k];
        if(p*p>hi) break;
        I v=lo+(p-lo%p)%p;
        if(v%2==0) v+=p;
        v=std::max(v,p*p);
        for(I j=(v-lo)/2;j<n;j+=p) alive[j]=0;
    }
}

// Generate the small conductors separately from the audited shell masks.
// The initial 30-wheel retains prime self-headers, then removes guarded rays.
extern "C" I native_conductors(I limit,const U* seed,I seed_count,U* out) {
    constexpr I block=1000000;
    const I size=(limit+1)/2;
    const I blocks=(size+block-1)/block;
    std::vector<std::vector<U>> cells(blocks);
    #pragma omp parallel for num_threads(8) schedule(dynamic)
    for(I h=0;h<blocks;++h) {
        I lo=1+2*h*block;
        I n=std::min(block,size-h*block);
        I hi=lo+2*(n-1);
        std::vector<B> p(n);
        constexpr B wheel[15]={1,0,0,1,0,1,1,0,1,1,0,1,0,0,1};
        for(I j=0;j<n;++j) p[j]=wheel[(lo/2+j)%15];
        if(lo==1 && n>=3) {p[0]=0;p[1]=1;p[2]=1;}
        for(I i=3;i<seed_count;++i) {
            I q=seed[i];
            if(q*q>hi) break;
            for(I j=onset(q,lo);j<n;j+=q) p[j]=0;
        }
        for(I j=0;j<n;++j) if(p[j]) cells[h].push_back(lo+2*j);
    }
    I a=0;
    if(limit>=2) out[a++]=2;
    for(const auto& v:cells) {
        std::copy(v.begin(),v.end(),out+a);
        a+=v.size();
    }
    return a;
}
