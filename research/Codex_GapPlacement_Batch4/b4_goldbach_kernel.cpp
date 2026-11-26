#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <vector>

using I=std::int64_t;
using U=std::uint32_t;
using H=std::uint16_t;
using B=std::uint8_t;
using Word=std::uint64_t;

extern "C" void global_owners(I end,const U* roots,I count,H* lpf,U* gpf) {
    const I n=(end+1)/2;
    for(I k=1;k<count;++k) {
        const I q=roots[k];
        for(I j=q*q/2;j<n;j+=q) if(!lpf[j]) lpf[j]=q;
    }
    for(I j=1;j<n;++j) if(lpf[j]) {
        const I t=(2*j+1)/lpf[j];
        gpf[j]=std::max<U>(lpf[j],lpf[t/2]?gpf[t/2]:t);
    }
}

static Word read_word(const Word* x,I count,I offset) {
    const I q=offset/64;
    const int r=offset%64;
    Word out=q<count ? x[q]>>r : 0;
    if(r && q+1<count) out|=x[q+1]<<(64-r);
    return out;
}

static Word lower_mask(int n) {
    return n==64 ? ~Word(0) : (Word(1)<<n)-1;
}

extern "C" void bitset_ledger(const Word* f,const Word* reverse,I slots,const I* targets,I count,
                               I a0,I max_a,I* output) {
    const I words=(slots+63)/64;
    Word species[6][6]{};
    for(int i=0;i<6;++i)
        for(int j=0;j<64;++j) species[i][(i+j)%6]|=Word(1)<<j;
    #pragma omp parallel for num_threads(8)
    for(I j=0;j<count;++j) {
        const I E=targets[j], M=E/2;
        const I stop=std::min(M,max_a);
        const I a=a0/2;
        const I n=(stop-a0)/2+1;
        I* out=output+14*j;
        out[0]=E;
        out[1]=n;
        for(I h=0;h<n;h+=64) {
            const Word mask=lower_mask(std::min<I>(64,n-h));
            const Word l=read_word(f,words,a+h)&mask;
            const Word u=read_word(reverse,words,slots-M+a+h)&mask;
            const Word pair=l&u;
            out[2]+=__builtin_popcountll(l);
            out[3]+=__builtin_popcountll(u);
            const I w=__builtin_popcountll(pair);
            out[6]+=w;
            const Word chiral=((a+h)%2) ? 0xaaaaaaaaaaaaaaaaULL : 0x5555555555555555ULL;
            out[7]+=2*I(__builtin_popcountll(pair&chiral))-w;
            for(int r=0;r<6;++r) out[8+r]+=__builtin_popcountll(pair&species[(a+h)%6][r]);
        }
        out[4]=out[2]-out[6];
        out[5]=n-out[2]-out[3]+out[6];
    }
}

extern "C" void growing(const H* lpf,const U* roots,I num,I E,I a0,I a_max,
    const I* cuts,I k_count,I* output) {
    const I M=E/2;
    const I top=std::min(M,a_max);
    const I upper=E-a0;
    std::vector<int> root_index(roots[num-1]+1,-1);
    for(int j=0;j<num;++j) root_index[roots[j]]=j;
    std::vector<I> hist(k_count*num), pref(num+1);
    std::vector<int> starts(k_count);
    for(int k=0;k<k_count;++k)
        starts[k]=std::upper_bound(roots,roots+num,cuts[k])-roots;
    for(I a=a0;a<=top;a+=2) {
        if(lpf[a/2]) continue;
        const I b=E-a;
        const I owner=lpf[b/2];
        if(owner && owner<=cuts[k_count-1]) continue; // cutoffs are descending.
        std::array<int,12> ps{};
        int m=0;
        if(owner) {
            I r=b;
            while(r>1) {
                const I p=lpf[r/2] ? lpf[r/2] : r;
                if(p*p<=b) ps[m++]=root_index[p];
                do { r/=p; } while(r%p==0);
            }
        }
        for(int k=0;k<k_count;++k) {
            if(owner && owner<=cuts[k]) continue;
            I* x=output+9*k;
            ++x[0]; x[1]+=m; x[2]+=m*(m-1)/2; x[3]+=m*(m-1)*(m-2)/6;
            x[4]+=(m==0);
            x[5]=std::max<I>(x[5],m);
            for(int j=0;j<m;++j) ++hist[k*num+ps[j]];
        }
    }
    for(int k=0;k<k_count;++k) {
        I* x=output+9*k;
        I* h=hist.data()+k*num;
        const int first=starts[k];
        const I cutoff=upper/roots[first];
        pref[0]=0;
        I sum_squares=0;
        for(int j=0;j<num;++j) {
            pref[j+1]=pref[j]+h[j];
            sum_squares+=h[j]*h[j];
        }
        assert(pref[num]==x[1]);
        x[6]=(x[1]*x[1]-sum_squares)/2;
        int end=num-1;
        for(int j=first;j<num;++j) {
            while(end>j && I(roots[j])*roots[end]>cutoff) --end;
            if(end<=j) break;
            x[7]+=h[j]*(pref[end+1]-pref[j+1]);
        }
        x[8]=roots[first];
    }
}

extern "C" void cubic_exchange(const H* lpf,I E,I z,I a0,I a_max,I* out) {
    const I M=E/2, end=std::min(M,a_max);
    for(I a=a0;a<=end;a+=2) {
        const I b=E-a;
        const bool A=!lpf[a/2], B=!lpf[b/2];
        const bool ar=a>z && (A || lpf[a/2]>z);
        const bool br=B || lpf[b/2]>z; // upper physical b > z in these frames
        if(br && !B) {
            const I q=b/lpf[b/2];
            assert(!lpf[q/2] && q>=lpf[b/2] && lpf[b/2]>z);
        }
        if(ar && br) ++out[(A?0:2)+(B?0:1)];
        out[4]+=ar&&A&&br;
        out[5]+=a<=z&&A&&br;
        out[6]+=ar&&br&&!B;
        out[7]+=a<=z&&A&&br&&!B;
        out[8]+=a<=z&&A&&B;
    }
}

extern "C" void burau(const H* lpf,I E,I B0,I tile,I* out) {
    const I M=E/2, H0=M-2;
    I last[2]{}, gaps[2]{}, global_last[2]{}, global_gap[2]{}, energy=0;
    I idx=0;
    auto close=[&](I start,I stop) {
        I* y=out+6*idx;
        y[0]=start; y[1]=stop;
        for(int k=0;k<2;++k) {
            y[2+k]=std::max(gaps[k],stop-last[k]);
            gaps[k]=0;
            last[k]=stop;
        }
        ++idx;
    };
    I cell_lo=0, cell_hi=std::min(tile,H0);
    for(I r=(M%2 ? 2:1);r<H0;r+=2) {
        const I a=M-r,b=M+r;
        const I q=lpf[b/2];
        const bool screened=!lpf[a/2] && (q==0 || q>B0) && M%a!=0;
        const bool semiprime=q>B0 && std::gcd(b,M)==1;
        if(screened || semiprime) {
            const bool keep[2]={screened,semiprime};
            while(r>=cell_hi) {
                close(cell_lo,cell_hi);
                cell_lo=cell_hi;
                cell_hi=std::min(cell_lo+tile,H0);
            }
            for(int k=0;k<2;++k) if(keep[k]) {
                I* y=out+6*idx;
                if(r>cell_lo) { ++y[4+k]; gaps[k]=std::max(gaps[k],r-last[k]); last[k]=r; }
                const I d=r-global_last[k];
                global_gap[k]=std::max(global_gap[k],d);
                if(k==0) energy+=d*d;
                global_last[k]=r;
            }
        }
    }
    while(cell_lo<H0) {
        close(cell_lo,cell_hi);
        cell_lo=cell_hi;
        cell_hi=std::min(cell_lo+tile,H0);
    }
    I* g=out+6*idx;
    g[0]=std::max(global_gap[0],H0-global_last[0]);
    g[1]=std::max(global_gap[1],H0-global_last[1]);
    const I d=H0-global_last[0];
    g[2]=energy+d*d;
}
