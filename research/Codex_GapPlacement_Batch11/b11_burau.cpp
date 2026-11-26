#include <cstdint>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdlib>
#include <cstring>
using I=int64_t; using U=uint32_t; using B=uint8_t; using W=uint64_t;
static void varint(std::vector<B>& v,W x){
    while(x>=128){v.push_back((x&127)|128);x>>=7;}v.push_back(x);
}
static W mix(W x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
static I initial(I first,I step,I p,I delta,I phase){
    I start=std::max<I>(0,(p*p-first-delta+step-1)/step);
    I inv=(step==2)?(p+1)/2:((p%6==1?5:1)*p+1)/6;
    I residue=(phase-(first+delta+start*step)%p+p)%p;
    return start+(residue*inv)%p;
}
// Control 0 uses the physical origin, 1 greedily maximizes new deaths, and 2 samples phases.
// Output columns are unsigned delta-coded per active stage. Zero rows follow by conductor enumeration.
extern "C" I ledger(I first,I n,I step,I left,I right,I z,const U* ps,I np,I control,W seed,
                    B* status,W* stats,void** bytes,I* length,W* maxima){
    int arms=step==6?2:1;
    std::vector<U> id(n,0),place(1);
    for(I j=0;j<np && ps[j]<=z;++j){
        I p=ps[j];if(step%p==0)continue;
        for(int arm=0;arm<arms;++arm)
            for(I t=initial(first,step,p,arm*2,0);t<n;t+=p)id[t]=UINT32_MAX;
    }
    for(I t=0;t<n;++t)if(id[t]!=UINT32_MAX){id[t]=place.size();place.push_back(t);status[t]=1;}
    I m=place.size()-1;place.push_back(n);
    std::vector<U> prev(m+2),next(m+2);std::vector<B> hit(m+2);
    // Arithmetic owners exist on the pinned carrier. Factor exponents are stripped exactly once.
    std::vector<I> rem(control?0:arms*(m+1));
    std::vector<U> last(control?0:arms*(m+1));
    for(I j=0;j<m+2;++j){prev[j]=j?j-1:0;next[j]=j+1;}
    auto x=[&](U j)->I{return j==0?left:(j==m+1?right:first+step*place[j]);};
    if(!control)for(I j=1;j<=m;++j)for(int arm=0;arm<arms;++arm)rem[arms*j+arm]=x(j)+arm*2;
    std::vector<B> stream;W previous=0;I alive=m;stats[0]=m;
    for(I j=0;j<np;++j){
        I p=ps[j];if(p<=z || step%p==0)continue;
        I phase=0;
        if(control==1 && alive){
            std::vector<U> score(p);
            for(U k=next[0];k!=m+1;k=next[k]){
                I v=x(k);for(int arm=0;arm<arms;++arm)if(v+arm*2>=p*p)++score[(v+arm*2)%p];
            }
            phase=std::max_element(score.begin(),score.end())-score.begin();
        }else if(control==2){
            seed+=0x9e3779b97f4a7c15ULL;
            // Rejection sampling removes modulo bias in the deterministic pseudorandom control.
            W word=mix(seed);W limit=(W(0)-W(p))%W(p);
            while(word<limit){seed+=0x9e3779b97f4a7c15ULL;word=mix(seed);}
            phase=word%p;
        }
        std::array<W,9> v{}; // lower/upper deaths, lower/upper repeats, first other-arm hit, two gains, then first arm incidences
        for(int arm=0;arm<arms;++arm){
            for(I t=initial(first,step,p,2*arm,phase);t<n;t+=p){
                U k=id[t];if(k==UINT32_MAX)continue;
                if(!control){
                    I idx=arms*k+arm;I &r=rem[idx];
                    if(r%p)return 1;
                    do{r/=p;}while(r%p==0);
                    last[idx]=p;
                }
                if(!(hit[k]&(1<<arm))){++v[7+arm];if(hit[k])++v[4];}
                if(hit[k])++v[2+arm];
                else{
                    U l=prev[k],r=next[k];++v[arm];--alive;
                    const W gain=2ULL*(k-l)*(r-k);
                    maxima[j]=std::max(maxima[j],gain);v[5]+=gain;
                    v[6]+=2ULL*(x(k)-x(l))*(x(r)-x(k));
                    next[l]=r;prev[r]=l;status[t]=2;
                    if(!alive && !stats[14])stats[14]=p;
                }
                hit[k]|=1<<arm;
            }
        }
        for(int h=0;h<9;++h)stats[2+h]+=v[h];
        if(v[0]+v[1]+v[2]+v[3] || control){
            varint(stream,p-previous);previous=p;varint(stream,phase);
            for(W w:v)varint(stream,w);
        }
    }
    if(!control)for(I k=1;k<=m;++k)for(int arm=0;arm<arms;++arm){
        I ix=arms*k+arm;if(last[ix]){
            I gp=std::max<I>(last[ix],rem[ix]);I address=x(k)+arm*2;
            if(address%gp)return 2;
            stats[11+arm]+=mix(W(address)^mix(gp));++stats[15+arm];
        }
    }
    stats[1]=alive;
    *bytes=malloc(std::max<size_t>(1,stream.size()));*length=stream.size();
    if(!stream.empty())memcpy(*bytes,stream.data(),stream.size());
    return 0;
}
extern "C" void release_ledger(void* p){free(p);}
