#include <cstdint>
#include <vector>
#include <array>
#include <algorithm>
#include "../Codex_GapPlacement_Batch8/b8_t3_kernel.cpp"
using W=uint64_t;
static W mix13(W x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Shard{
    std::vector<U> death;
    std::vector<W> raw,repeats;
    W count=0,gpf=0,lpf=0,prime=0;
    I errors=0;
};
// Independent ordinary segmented sieve, descending least-owner assignment,
// and residual factor extraction on the small-conductor head.
extern "C" I audit_shell(I first,I n,const U* ps,I np,I z,const I* limits,I ns,const I* edges,I ne,I depth,W* sums,W* rows,W* repeats,W* occupied){
    constexpr I chunk=1<<24;
    I pieces=(n+chunk-1)/chunk;
    std::vector<Shard> shards(pieces);
    I small=std::upper_bound(ps,ps+np,z)-ps;
    #pragma omp parallel for num_threads(5) schedule(dynamic)
    for(I t=0;t<pieces;++t){
        auto& s=shards[t];I size=std::min(chunk,n-chunk*t),lo=first+2*t*chunk,hi=lo+2*(size-1);
        std::vector<B> mask(size);classical_segment(lo,hi,ps,small,mask.data());
        std::vector<U> address(size,UINT32_MAX);
        std::vector<I> residual;residual.reserve(size/8);
        for(I i=0;i<size;++i)if(mask[i]){address[i]=residual.size();residual.push_back(lo+2*i);}
        s.death.assign(residual.size(),0);std::vector<U> greatest(residual.size());
        s.raw.assign(ns,0);s.repeats.assign(ne,0);I stage=ns-1;
        for(I j=np;j-->small;){
            I p=ps[j];while(stage&&p<=limits[stage-1])--stage;
            I k=std::max<I>(p,(lo+p-1)/p);k+=(k%2==0);
            for(I i=(k*p-lo)/2;i<size;i+=p){
                U ord=address[i];if(ord==UINT32_MAX)continue;
                ++s.raw[stage];
                if(s.death[ord])++s.repeats[std::lower_bound(edges,edges+ne,s.death[ord])-edges];
                s.death[ord]=p;
                if(!greatest[ord])greatest[ord]=p;
                do{residual[ord]/=p;}while(residual[ord]%p==0);
            }
        }
        classical_segment(lo,hi,ps,np,mask.data());
        for(I i=0;i<size;++i){
            U ord=address[i];bool alive=ord!=UINT32_MAX&&!s.death[ord];
            s.errors+=alive!=bool(mask[i]);
            if(alive){++s.count;s.prime+=mix13(lo+2*i);}
            if(ord!=UINT32_MAX&&!alive){
                W x=lo+2*i,g=std::max<I>(residual[ord],greatest[ord]),p=s.death[ord];
                s.errors+=x%g||x%p||g<p;
                s.gpf+=mix13(x^mix13(g));s.lpf+=mix13(x^mix13(p));
            }
        }
    }
    struct Node{I i;U p;};
    std::vector<Node> stack={{-1,UINT32_MAX}};I index=0,errors=0;
    auto consume=[&](U p){
        while(stack.size()>1 && stack.back().p<=p){
            auto node=stack.back();stack.pop_back();
            I b=std::lower_bound(limits,limits+ns,node.p)-limits;
            W left=node.i-stack.back().i,right=index-node.i;
            auto r=rows+5*b;W gain=2*left*right;
            ++r[1];r[2]=std::max(r[2],gain);r[3]+=gain;r[4]=std::max(r[4],left+right);
        }
        if(!p||p==UINT32_MAX)stack[0]={index,UINT32_MAX};
        else stack.push_back({index,p});
    };
    I size=0;for(const auto& s:shards)size+=s.death.size();
    I blocks=I(1)<<depth;
    std::vector<U> last(blocks);
    for(const auto& s:shards){
        for(I e=0;e<ne;++e)repeats[e]+=s.repeats[e];
        for(I i=0;i<ns;++i)rows[5*i]+=s.raw[i];
        for(U p:s.death){
            I tile=((index+1)*blocks-1)/size;U stop=p?p:UINT32_MAX;
            last[tile]=std::max(last[tile],stop);consume(stop);++index;
        }
        sums[1]+=s.count;sums[2]+=s.gpf;sums[3]+=s.lpf;sums[4]+=s.prime;errors+=s.errors;
    }
    consume(UINT32_MAX);sums[0]=index;
    for(I d=depth;d>=0;--d){
        std::vector<W> stops(ns+1);
        for(I j=0;j<blocks;++j)++stops[std::lower_bound(limits,limits+ns,last[j])-limits];
        W live=blocks;
        for(I j=0;j<ns;++j){live-=stops[j];occupied[d*ns+j]=live;}
        for(I j=0;j<blocks/2;++j)last[j]=std::max(last[2*j],last[2*j+1]);
        blocks/=2;
    }
    return errors;
}
