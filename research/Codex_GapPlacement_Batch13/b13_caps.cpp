#include <algorithm>
#include <vector>
#include <cstdint>
#include <limits>
using I=int64_t; using U=uint32_t; using W=uint64_t;
static I onset(I x,I stride,I p,I arm){
    I v=x+2*arm;
    I index=std::max<I>(0,(p*p-v+stride-1)/stride);
    I inv=stride==2?(p+1)/2:((p%6==1?5:1)*p+1)/6;
    return index+((p-(v+stride*index)%p)*inv)%p;
}
struct Head{
    I n=0,offset=0,count=0;
    std::vector<W> bits;
    std::vector<U> rank;
    void build(I x,I size,I stride,const U* ps,I np,I z){
        n=size;bits.assign((n+63)/64,~W(0));
        if(n%64)bits.back()=(W(1)<<(n%64))-1;
        for(I j=1;j<np&&ps[j]<=z;++j){
            I p=ps[j];if(stride%p==0)continue;
            for(int arm=0;arm<(stride==6?2:1);++arm)
                for(I k=onset(x,stride,p,arm);k<n;k+=p)bits[k/64]&=~(W(1)<<(k%64));
        }
        rank.resize(bits.size());
        for(size_t j=0;j<bits.size();++j){rank[j]=count;count+=__builtin_popcountll(bits[j]);}
    }
};
// Histogram guarded incidence unions inside dyadic head blocks. Each cutoff
// gets a prefix union and (on twin windows) a separately charged suffix union.
static I calculate(I x,I n,I step,const U* ps,I np,I z,const I* qs,I nq,
                      const I* end,I ns,I* out,I maxdepth,bool trace){
    constexpr I chunk=1<<24;
    I pieces=(n+chunk-1)/chunk;
    std::vector<Head> heads(pieces);
    #pragma omp parallel for num_threads(6) schedule(dynamic)
    for(I t=0;t<pieces;++t)heads[t].build(x+step*t*chunk,std::min(chunk,n-t*chunk),step,ps,np,z);
    I m=0;for(auto& h:heads){h.offset=m;m+=h.count;}
    int depth=11;while(depth<maxdepth && (I(1)<<(depth+1))*16<=m)++depth;
    I nt=I(1)<<depth, channels=1+nq*(step==6?2:1);
    std::vector<U> hist(ns*channels*nt);
    #pragma omp parallel for num_threads(6) schedule(dynamic)
    for(I t=0;t<pieces;++t){
        auto& h=heads[t];if(!h.count)continue;
        I first=x+t*chunk*step;
        auto tile=[&](I i){return ((h.offset+i+1)*nt-1)/m;};
        I base=tile(0),width=tile(h.count-1)-base+1;
        std::vector<U> counts(ns*channels*width);
        std::vector<uint8_t> seen(h.count,0);
        I j=std::upper_bound(ps,ps+np,z)-ps;
        for(I b=0;b<ns;++b){
            for(;j<np && ps[j]<=end[b];++j){
                I p=ps[j];if(step%p==0)continue;
                I bucket=std::lower_bound(qs,qs+nq,p)-qs;
                for(int arm=0;arm<(step==6?2:1);++arm)
                    for(I k=onset(first,step,p,arm);k<h.n;k+=p){
                        W bit=W(1)<<(k%64),mask=h.bits[k/64];if(!(mask&bit))continue;
                        I idx=h.rank[k/64]+__builtin_popcountll(mask&(bit-1));
                        I col=tile(idx)-base;
                        auto row=counts.data()+b*channels*width+col;
                        ++row[0];
                        if(bucket<nq && seen[idx])++row[(1+bucket)*width];
                        if(step==6 && seen[idx]){
                            // Previous conductor's bucket is sufficient for every suffix test.
                            for(I q=0;q<seen[idx]-1;++q)++row[(1+nq+q)*width];
                        }
                        seen[idx]=bucket+1;
                    }
            }
        }
        #pragma omp critical
        for(I i=0;i<ns*channels;++i)
            for(I k=0;k<width;++k)hist[i*nt+base+k]+=counts[i*width+k];
    }
    I nv=channels-1;
    for(I v=0;v<nv;++v){
        I q=v%nq;
        std::vector<I> cost(nt),pref(nt+1);
        for(I b=0;b<ns;++b){
            auto h=hist.data()+b*channels*nt;I raw=0;
            for(I k=0;k<nt;++k){
                I val=h[k];raw+=val;
                for(I c=0;c<=q;++c)val-=h[(1+c)*nt+k];
                if(v>=nq)val-=h[(1+nq+q)*nt+k];
                cost[k]+=val;pref[k+1]=pref[k]+cost[k];
            }
            I best=m+2,bd=0,bq=0;
            for(int d=0;d<=depth;++d){
                I blocks=I(1)<<d,per=nt/blocks,L=-1,D=0,qualified=0;
                for(I k=0;k<blocks;++k){
                    I lo=k*m/blocks,hi=(k+1)*m/blocks;
                    if(hi-lo>pref[(k+1)*per]-pref[k*per]){
                        D=std::max(D,hi-1-L);L=lo;++qualified;
                    }
                }
                D=std::max(D,m-L);
                if(D<best){best=D;bd=d;bq=qualified;}
                if(trace && d>=19){
                    I* r=out+(((d-19)*nv+v)*ns+b)*5;
                    r[0]=raw;r[1]=best;r[2]=bd;r[3]=bq;r[4]=pref[nt];
                }
            }
            if(trace)continue;
            I* r=out+(v*ns+b)*5;
            r[0]=raw;r[1]=best;r[2]=bd;r[3]=bq;r[4]=pref[nt];
        }
    }
    return m;
}

extern "C" I profiles(I x,I n,I step,const U* ps,I np,I z,const I* qs,I nq,const I* end,I ns,I* out){
    return calculate(x,n,step,ps,np,z,qs,nq,end,ns,out,19,false);
}
extern "C" I depth_trace(I x,I n,I step,const U* ps,I np,I z,const I* qs,I nq,const I* end,I ns,I* out){
    return calculate(x,n,step,ps,np,z,qs,nq,end,ns,out,22,true);
}
