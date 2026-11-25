#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>

using I=std::int64_t;
using U=std::uint32_t;
using H=std::uint16_t;
using B=std::uint8_t;

void native_owner_field(I end,const U* p,I count,H* low) {
    constexpr I cell=800000;
    const I slots=(end+1)/2;
    #pragma omp parallel for num_threads(8) schedule(dynamic)
    for(I off=0;off<slots;off+=cell) {
        I n=std::min(cell,slots-off);
        I lo=2*off+1,hi=lo+2*(n-1);
        H* dst=low+off;
        for(I k=1;k<count && I(p[k])*p[k]<=hi;++k) {
            I q=p[k],j=std::max(q,(lo+q-1)/q);
            j+=j%2==0;
            for(I x=(j*q-lo)/2;x<n;x+=q) if(!dst[x]) dst[x]=p[k];
        }
    }
}

extern "C" void board_native(I end,const U* p,I n,H* low) {
    native_owner_field(end,p,n,low);
}

extern "C" void board_audit(I end,const U* p,I n,H* low,B* truth) {
    // Conventional Eratosthenes, with a descending owner pass over each
    // physical segment so independent strikes overwrite to the least owner.
    constexpr I cell=2000000;
    const I slots=(end+1)/2;
    #pragma omp parallel for num_threads(8) schedule(dynamic)
    for(I off=0;off<slots;off+=cell) {
        const I stop=std::min(slots,off+cell);
        const I lo=off*2+1,hi=2*(stop-1)+1;
        std::fill(truth+off,truth+stop,1);
        for(I k=n-1;k>=1;--k) {
            const I d=p[k];
            if(d*d>hi) continue;
            I x=std::max(d*d,lo+(d-lo%d)%d);
            if(x%2==0) x+=d;
            for(;x<=hi;x+=2*d) {
                truth[x/2]=0;
                low[x/2]=d;
            }
        }
    }
    truth[0]=0;
}

extern "C" void greatest(I end,const H* low,U* high) {
    const I slots=(end+1)/2;
    for(I j=1;j<slots;++j) if(low[j]) {
        const I q=(2*j+1)/low[j];
        high[j]=std::max<U>(low[j],low[q/2]?high[q/2]:q);
    }
}

static void histogram_pair(const U* ps, I n, const I* counts,I stop,I& all,I& dense) {
    std::vector<I> pre(n+1);
    I dot=0;
    for(I j=0;j<n;++j) { pre[j+1]=pre[j]+counts[j]; dot+=counts[j]*counts[j]; }
    all=(pre[n]*pre[n]-dot)/2;
    I k=n-1;
    dense=0;
    for(I j=0;j<n;++j) {
        while(k>j && I(ps[j])*ps[k]>stop) --k;
        if(k<=j) break;
        dense+=counts[j]*(pre[k+1]-pre[j+1]);
    }
}

// Columns F, U, P2, P3, W, max_m, all_reference, dense_reference, Y,
// unguarded_U_in_horizon, bare_pairs_in_horizon, squares, p_star,
// sparse_below, sparse_in, sparse_above, sparse_hits, example_p, example_q, example_a.
extern "C" void center_profiles(const H* low,const B* truth,I use_truth,
    const U* p,I np,const I* es,I ne,const I* zs,I nz,I lower,
    I count_raw,I count_bare,I* out,I* omc,I* hist) {
    std::vector<int> index(p[np-1]+1,-1);
    for(int i=0;i<np;++i) index[p[i]]=i;
    #pragma omp parallel for num_threads(8) schedule(dynamic)
    for(I it=0;it<ne;++it) {
        const I E=es[it], M=E/2;
        const I* z=zs+it*nz;
        I min_z=z[0];
        for(I j=1;j<nz;++j) min_z=std::min(min_z,z[j]);
        I* t=omc+8*it;
        I upper=E-lower;
        const I a_last=(M%2==0)?M-1:M;
        t[0]=E;
        t[1]=(a_last-lower)/2+1;
        for(I a=lower;a<=a_last;a+=2) {
            const I b=E-a;
            const bool A=use_truth ? truth[a/2] : !low[a/2];
            const bool B0=use_truth ? truth[b/2] : !low[b/2];
            t[2]+=A; t[3]+=B0;
            if(!A) continue;
            if(B0) {++t[6]; t[7]+=a%4==1?1:-1;}
            const I lp=low[b/2];
            if(lp && lp<=min_z && !count_raw) continue;
            std::array<U,16> fs{};
            int m=0;
            if(lp) {
                I r=b;
                while(r>1) {
                    const I q=low[r/2]?low[r/2]:r;
                    if(q<=p[np-1] && q*q<=b) fs[m++]=q;
                    do {r/=q;} while(r%q==0);
                }
            }
            for(I j=0;j<nz;++j) {
                I* x=out+(it*nz+j)*20;
                I* H0=hist+(it*nz+j)*np*3;
                if(count_raw) {
                    for(int u=0;u<m;++u) if(fs[u]>z[j]) {
                        ++x[8]; ++H0[2*np+index[fs[u]]];
                    }
                }
                if(lp && lp<=z[j]) continue;
                ++x[0]; x[1]+=m; x[2]+=m*(m-1)/2; x[3]+=m*(m-1)*(m-2)/6;
                x[4]+=B0; x[5]=std::max<I>(x[5],m);
                for(int u=0;u<m;++u) ++H0[index[fs[u]]];
                if(count_bare && lp) {
                    assert(m==1);
                    I q=b/lp;
                    assert(q>=lp && !low[q/2]);
                    ++x[9];
                    ++H0[np+index[lp]];
                    x[11]+=(q==lp);
                    if(q!=lp && q*q<=E) {
                        assert(index[q]>=0);
                        ++x[9]; ++x[10]; ++H0[np+index[q]];
                        if(!x[17]) {x[17]=lp;x[18]=q;x[19]=a;}
                    }
                }
            }
        }
        t[4]=t[2]-t[6];t[5]=t[1]-t[2]-t[3]+t[6];
        for(I j=0;j<nz;++j) {
            I* x=out+(it*nz+j)*20;
            I* h=hist+(it*nz+j)*np*3;
            I start=std::upper_bound(p,p+np,z[j])-p;
            I end=std::upper_bound(p,p+np,E,[](I n,U q){return n<I(q)*q;})-p;
            if(start>=end) continue;
            x[12]=p[start];
            histogram_pair(p+start,end-start,h+start,upper/p[start],x[6],x[7]);
            if(count_bare) {
                for(I a=start;a<end;++a) for(I b=a+1;b<end;++b) {
                    I sem=I(p[a])*p[b];
                    if(sem<=upper/p[start]) continue;
                    if(sem<E-a_last) ++x[13];
                    else if(sem>upper) ++x[15];
                    else {
                        ++x[14];
                        const I A=E-sem;
                        if(use_truth ? truth[A/2] : !low[A/2]) ++x[16];
                    }
                }
                assert(x[10]==x[16]);
            }
        }
    }
}

// The clip engine holds each site's guarded conductors separately from both
// unique owners. A suffix of early-cutoff buckets feeds the three R views.
struct Site {
    std::array<H,8> ps{};
    B m=0;
};
static I ray(I q,I lo) {
    I n=std::max(q,(lo+q-1)/q);
    return (q*(n+(n%2==0))-lo)/2;
}

extern "C" int clipped_profiles(I lo,I hi,I alo,I ahi,const I* es,I ne,
    const U* p,I np,const U* offsets,I no,const I* z,I nz,
    U* low,I* high,B* msite,I* out,I* omc) {
    const I n=(hi-lo)/2+1;
    const I min_z=z[nz-1];
    if(np>=65535 || nz>3) return 1;
    std::vector<Site> sites(n);
    std::vector<I> rem(n);
    for(I j=0;j<n;++j) rem[j]=lo+2*j;
    for(I k=1;k<np && I(p[k])*p[k]<=hi;++k) {
        const I q=p[k];
        for(I j=ray(q,lo);j<n;j+=q) {
            if(!low[j]) low[j]=q;
            high[j]=q;
            I t=rem[j];
            do { t/=q; } while(t%q==0);
            rem[j]=t;
            ++msite[j];
            if(low[j]>min_z) {
                auto& st=sites[j];
                if(st.m>=8) return 2;
                st.ps[st.m++]=k;
            }
        }
    }
    std::vector<I> u(n+1);
    for(I j=0;j<n;++j) {
        u[j+1]=u[j]+(low[j]==0);
        if(low[j]) high[j]=std::max(high[j],rem[j]);
    }
    std::vector<I>().swap(rem);
    #pragma omp parallel num_threads(10)
    {
        std::vector<I> hist(nz*np);
        #pragma omp for schedule(static)
        for(I j=0;j<ne;++j) {
            const I E=es[j];
            const I at=(E-alo-lo)/2;
            I* t=omc+j*8;
            t[0]=E;t[1]=(ahi-alo)/2+1;t[2]=no;t[3]=u[at+1]-u[at+1-t[1]];
            std::fill(hist.begin(),hist.end(),0);
            for(I i=0;i<no;++i) {
                const U off=offsets[i];
                const I b=at-off;
                const U lp=low[b];
                if(lp && lp<=min_z) continue;
                auto& s=sites[b];
                const I m=s.m;
                if(!lp) {
                    ++t[6]; t[7]+=(alo/2+off)%2?-1:1;
                }
                for(I k=nz-1;k>=0;--k) {
                    if(lp && lp<=z[k]) break;
                    I* row=out+(j*nz+k)*9;
                    ++row[0];row[1]+=m;row[2]+=m*(m-1)/2;row[3]+=m*(m-1)*(m-2)/6;
                    row[4]+=(!lp);row[5]=std::max(row[5],m);
                    I* h=hist.data()+k*np;
                    for(I s0=0;s0<m;++s0) ++h[s.ps[s0]];
                }
            }
            t[4]=t[2]-t[6];t[5]=t[1]-t[2]-t[3]+t[6];
            for(I k=0;k<nz;++k) {
                I start=std::upper_bound(p,p+np,z[k])-p;
                I* row=out+(j*nz+k)*9;
                row[8]=p[start];
                histogram_pair(p+start,np-start,hist.data()+k*np+start,(E-alo)/p[start],row[6],row[7]);
            }
        }
    }
    return 0;
}

extern "C" void audit_owners_clip(I lo,I hi,const U* p,I np,U* low,I* high,B* raw) {
    const I size=(hi-lo)/2+1;
    constexpr I width=1000000;
    #pragma omp parallel for num_threads(8) schedule(dynamic)
    for(I off=0;off<size;off+=width) {
        I n=std::min(width,size-off);
        I left=lo+2*off,right=left+2*(n-1);
        std::vector<I> res(n);
        for(I j=0;j<n;++j) res[j]=left+2*j;
        for(I q=np-1;q>=1;--q) {
            I r=p[q];
            if(r*r>right) continue;
            I first=std::max(r*r,left+(r-left%r)%r);
            if(first%2==0) first+=r;
            for(I j=(first-left)/2;j<n;j+=r) {
                low[off+j]=r;
                if(!high[off+j]) high[off+j]=r;
                ++raw[off+j];
                I b=res[j];
                do { b/=r; } while(b%r==0);
                res[j]=b;
            }
        }
        for(I j=0;j<n;++j) if(low[off+j]) high[off+j]=std::max(high[off+j],res[j]);
    }
}

// For any odd composite above the prefix, its cofactor x/LPF is <= end/3.
// The audit only needs the prefix GPF field resident to stream the tail.
extern "C" void greatest_tail(I from,I n,const H* low,const U* prefix,U* out) {
    #pragma omp parallel for num_threads(8) schedule(static)
    for(I j=0;j<n;++j) {
        const I k=from+j;
        if(!low[k]) {out[j]=0;continue;}
        const I q=(2*k+1)/low[k];
        out[j]=std::max<U>(low[k],low[q/2]?prefix[q/2]:q);
    }
}
