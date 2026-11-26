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

extern "C" I h1_segment(I lo,I hi,I z,I c,I width,I ambient,I shell_first,I shell_width,
    const U* primes,I count,B* out,I* sums,I* raw,const I* cut,const B* cof,I cofmax,I* hist) {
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
        for(I j=onset(p,lo);j<size;j+=p) {
            auto& v=middle[j];
            if(v>>16) {
                if(out[j]!=255) return 2;
                continue;
            }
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
            for(I j=j0;j<size;j+=p) {
                const bool rough=out[j]!=255;
                if(rough) ++out[j];
                for(U v=middle[j];v;v>>=16) {
                    const I q=primes[(v&65535)-1];
                    if(q>high) continue;
                    const I product=q*p;
                    const int band=63-__builtin_clzll(q/z);
                    const int ratio=(product>shell_width*2)+(product>shell_width*4)+(product>shell_width*8);
                    I* cell=raw+((band*4+ratio)*18);
                    ++cell[0];
                    if(rough) {
                        ++cell[1];
                        dense+=q<=cutoff;
                        ++wide;
                    }
                    const I H=lo+2*j;
                    const int offset=8*(H-shell_first)/product;
                    const int phase=8*(shell_first%product)/product;
                    ++cell[2+offset];
                    ++cell[10+phase];
                    const I k=H/product;
                    const int regime=(k>1)+(k>z)+(k>=(z+1)*(z+1));
                    if(k>cofmax || (regime==2 && rough!=bool(cof[k])) ||
                        (regime==0 && !rough) || (regime==1 && rough)) return 4;
                    const int lg=63-__builtin_clzll(product);
                    const int bin=(lg*64)+((product>>(lg-6))&63);
                    int u=0;
                    while(u<8 && product<=cut[u]) ++u;
                    I* rec=hist+(bin*9+u)*8;
                    ++rec[2*regime];
                    rec[2*regime+1]+=rough;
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

// Write integral numerators of the centered sawtooth in units of 1/p.
extern "C" void saw_arc(I p,I start,I n,I* result) {
    auto weight=[p](I x) {return (x*x)%p-(x*x+2*x)%p;};
    I min=0,max=0,arc=0;
    for(I d=p-1;d>0;--d) {
        I r=p-d;
        if(r%2) r+=p;
        if(weight(r/2)==d) {max=d;break;}
    }
    for(I d=p-1;d>0;--d) {
        I r=d;
        if(r%2) r+=p;
        if(weight(r/2)==-d) {min=-d;break;}
    }
    for(I i=0;i<n%p;++i) arc+=weight((start+i)%p);
    result[0]=min;result[1]=max;result[2]=arc;
}

// Audit fixture: enumerate ambient-dense pair CRT hits via direct quotients.
extern "C" void pair_fixture(I lo,I hi,I z,I c,I cap,const U* p,I np,I* totals) {
    const I width=hi-lo+1;
    const I j0=std::upper_bound(p,p+np,z)-p;
    const I j1=std::upper_bound(p,p+np,c)-p;
    for(I j=j0;j<j1;++j) {
        const I a=p[j];
        for(I k=j1;k<np && I(p[k])*p[k]<=hi && I(p[k])*a<=cap;++k) {
            const I b=p[k], pq=a*b;
            I q=(std::max(lo,b*b)+pq-1)/pq;
            if(q%2==0) ++q;
            const I x=q*pq;
            if(x>hi) continue;
            const I d=63-__builtin_clzll(a/z);
            const int r=(pq>2*width)+(pq>4*width)+(pq>8*width);
            I* out=totals+((d*4+r)*18);
            ++out[0];
            bool rough=true;
            for(I m=1;m<j0;++m) if(x%p[m]==0) {rough=false;break;}
            if(rough) ++out[1];
            ++out[2+8*(x-lo)/pq];
            ++out[10+8*(lo%pq)/pq];
        }
    }
}
