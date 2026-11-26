#include <algorithm>
#include <array>
#include <cstdint>
#include <unordered_map>
#include <vector>
using I=int64_t;using U=uint32_t;using W=uint64_t;using B=uint8_t;
static I start(I x,I stride,I p,I shift){
    I k=std::max<I>(0,(p*p-x-shift+stride-1)/stride);
    I inv=stride==2?(p+1)/2:((p%6==1?5:1)*p+1)/6;
    I v=(x+shift+stride*k)%p;
    return k+((p-v)*inv)%p;
}
template<class Fn> static void ray(I x,I n,I stride,I p,I arm,Fn function){
    for(I i=start(x,stride,p,arm*2);i<n;i+=p)function(i);
}
// Small and grouped divisor-ray counts. A zero code means no head deletion.
// The result gives a guaranteed distance between successive surviving head
// indices, using only occupancy bounds on dyadic head blocks.
extern "C" I envelopes(I x,I n,I stride,const U* primes,I np,I z,I Q,const I* limits,I stages,I* out){
    const int arms=stride==6?2:1;
    std::vector<U> head(n,0);
    I j=0;
    for(;j<np&&primes[j]<=z;++j){
        I p=primes[j];if(stride%p==0)continue;
        for(int i=0;i<arms;++i)ray(x,n,stride,p,i,[&](I k){head[k]=UINT32_MAX;});
    }
    I m=0;for(I k=0;k<n;++k)if(head[k]!=UINT32_MAX)head[k]=m++;
    if(m==0)return 0;
    int depth_limit=11;
    while(depth_limit<19 && (I(1)<<(depth_limit+1))*16<=m)++depth_limit;
    const int tiles=1<<depth_limit;
    std::vector<B> grouped(m);
    std::vector<I> additive(tiles),reserved(tiles),pref(tiles+1);
    for(I band=0;band<stages;++band){
        I hits=0;
        while(j<np&&primes[j]<=limits[band]){
            I p=primes[j++];if(stride%p==0)continue;
            for(int i=0;i<arms;++i)ray(x,n,stride,p,i,[&](I k){
                U v=head[k];if(v==UINT32_MAX)return;
                I b=((I(v)+1)*tiles-1)/m;
                ++additive[b];++hits;
                if(p>Q || !grouped[v])++reserved[b];
                if(p<=Q)grouped[v]=1;
            });
        }
        I* row=out+7*band;row[0]=hits;
        for(int variant=0;variant<2;++variant){
            auto &cost=variant?reserved:additive;
            I best=m+1,depth=0,qualified=0;
            for(int j=0;j<tiles;++j)pref[j+1]=pref[j]+cost[j];
            for(int d=0;d<=depth_limit;++d){
                int count=1<<d,per=tiles/count;I L=-1,D=0,tile_loss=0,q=0;
                for(int b=0;b<count;++b){
                    I lo=m*b/count,hi=m*(b+1)/count;
                    tile_loss=pref[(b+1)*per]-pref[b*per];
                    if(hi-lo>tile_loss){
                        D=std::max(D,hi-1-L);L=lo;++q;
                    }
                }
                D=std::max(D,m-L);
                if(D<best){best=D;depth=d;qualified=q;}
            }
            row[1+variant*3]=best;row[2+variant*3]=depth;row[3+variant*3]=qualified;
        }
    }
    return m;
}
// Exact audit gains from the independently generated least-conductor field.
// Ties at one conductor follow increasing head index.
extern "C" I staged(I n,const B* state,const U* when,I stages,W* counts){
    std::vector<U> order(1,UINT32_MAX),stack(1,0),near(1);
    for(I k=0;k<n;++k)if(state[k]){
        if((state[k]==1)!=(when[k]==0))return -1;
        order.push_back(when[k]?when[k]:UINT32_MAX-1);
    }
    I m=order.size()-1;order.push_back(UINT32_MAX);near.resize(m+2);
    for(I k=1;k<=m;++k){
        while(order[stack.back()]<=order[k])stack.pop_back();
        near[k]=stack.back();stack.push_back(k);
    }
    stack.assign(1,m+1);
    for(I k=m;k>0;--k){
        while(order[stack.back()]<order[k])stack.pop_back();
        if(order[k]<UINT32_MAX-1){
            I p=order[k]-1;if(p>=stages)return -2;
            W* r=counts+3*p;
            W g=2ULL*(k-near[k])*(stack.back()-k);
            ++r[0];r[1]=std::max(r[1],g);r[2]+=g;
        }
        stack.push_back(k);
    }
    return m;
}
using Row=std::array<I,8>;
// Intersect guarded periods p and q on the physical 6-lattice. Enumerating
// their incidences via the two progressions enumerates the same CRT roots.
extern "C" void bilateral_floor(I first,I n,const U* primes,I np,I z,const I* cutoffs,I nc,I* out){
    std::vector<U> l(n),r(n),veto(n);
    std::vector<B> earliest(n,255);
    I Q=cutoffs[nc-1];
    for(I j=0;j<np;++j){
        I p=primes[j];if(p<=3 ||p>Q)continue;
        for(int arm=0;arm<2;++arm)ray(first,n,6,p,arm,[&](I k){
            if(p<=z){++veto[k];earliest[k]=std::min<I>(earliest[k],p);}
            else{U& t=(arm?r:l)[k];if(!t)t=p;}
        });
    }
    std::unordered_map<W,Row> groups;
    for(I k=0;k<n;++k)if(l[k]&&r[k]){
        W key=(W(l[k])<<32)|r[k];auto& a=groups[key];
        ++a[0];a[1]+=veto[k]==0;
        for(int s=0;s<3;++s){
            const I B0=7+2*s+2*(s>0);
            if(earliest[k]<=B0)continue;
            ++a[2+2*s];a[3+2*s]+=veto[k];
        }
    }
    for(const auto& entry:groups){
        I lp=entry.first>>32,up=entry.first&UINT32_MAX;
        const auto& a=entry.second;
        for(I i=0;i<nc;++i)if(std::max(lp,up)<=cutoffs[i]){
            I* r0=out+10*i;++r0[0];r0[1]+=a[0];r0[2]+=a[1];
            for(int s=0;s<3;++s){
                r0[3+s]+=std::max<I>(0,a[2+2*s]-a[3+2*s]);
                r0[6+s]+=a[2+2*s];
            }
        }
    }
}

