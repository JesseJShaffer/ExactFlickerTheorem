#include "../Codex_GapPlacement_Batch8/b8_t3_kernel.cpp"
#include <cstdint>
#include <array>
using W=uint64_t;
constexpr U INF=UINT32_MAX;
struct Cell {U population=0,last=0;};
extern "C" I shell_tiles(I x,I n,const U* p,I np,I z,const I* ends,I stages,
                        I width,I audit,W* output,W* global){
    const std::array<I,5> anchors={210,2310,4620,30030,60060};
    constexpr I chunk=1<<24;
    I shards=(n+chunk-1)/chunk;
    std::vector<std::vector<W>> sums(shards,std::vector<W>(stages+3));
    std::array<std::vector<Cell>,5> tiles;
    std::array<I,5> origin{};
    for(size_t w=0;w<anchors.size();++w){
        I quotient=x/anchors[w],row=anchors[w]*quotient+1;
        origin[w]=(x-row)/2;
        tiles[w].resize((n+origin[w]+width-1)/width);
    }
    std::array<U,2310> wheel{};
    for(I i=0;i<2310;++i)
        for(U q:{3,5,7,11})if((2*i+1)%q==0){wheel[i]=q;break;}
    #pragma omp parallel for num_threads(6) schedule(dynamic)
    for(I t=0;t<shards;++t){
        I from=t*chunk,size=std::min(chunk,n-from),lo=x+2*from,hi=lo+2*(size-1);
        std::vector<U> own(size);
        auto& s=sums[t];
        if(audit){
            for(I j=np;j-->1;){
                I q=p[j];if(q*q>hi)continue;
                I first=lo+(q-lo%q)%q;if(first%2==0)first+=q;
                first=std::max(first,q*q);
                for(I k=(first-lo)/2;k<size;k+=q)own[k]=q;
            }
            std::vector<B> truth(size);
            classical_segment(lo,hi,p,np,truth.data());
            for(I k=0;k<size;++k)s[stages+2]+=(bool(truth[k])!=(own[k]==0));
        }else{
            I r=(lo/2)%2310;
            for(I k=0;k<size;++k){own[k]=wheel[r];if(++r==2310)r=0;}
            for(I j=1;j<np;++j){
                I q=p[j];if(q<=11)continue;if(q*q>hi)break;
                for(I k=onset(q,lo);k<size;k+=q)if(!own[k])own[k]=q;
            }
        }
        std::vector<U> count(np);
        for(I i=0;i<size;++i){
            U q=own[i];
            if(q&&q<=z){own[i]=0;continue;}
            ++s[stages];
            if(q){
                // Conductor ownership is disjoint. Bin with a tiny ordered cut grid.
                ++s[std::lower_bound(ends,ends+stages,q)-ends];
            }else{
                own[i]=INF;
                if(!s[stages+1])s[stages+1]=lo+2*i;
            }
        }
        for(size_t w=0;w<anchors.size();++w){
            auto& a=tiles[w];I k=0;
            while(k<size){
                I i=from+k+origin[w],j=i/width;
                I len=std::min(size-k,width-i%width);
                U pop=0,last=0;
                for(I l=k;l<k+len;++l){pop+=own[l]!=0;last=std::max(last,own[l]);}
                if(i%width||len<width){
                    #pragma omp critical
                    {a[j].population+=pop;a[j].last=std::max(a[j].last,last);}
                }else a[j]={pop,last};
                k+=len;
            }
        }
    }
    for(auto& s:sums){
        for(I j=0;j<=stages;++j)global[j]+=s[j];
        if(!global[stages+1]&&s[stages+1])global[stages+1]=s[stages+1];
        global[stages+2]+=s[stages+2];
    }
    I m=global[stages];
    for(size_t w=0;w<anchors.size();++w){
        auto& a=tiles[w];
        for(I d=0;d<4;++d){
            std::vector<I> left(stages,-1),gap(stages),occupied(stages);
            I rank=0;W hash=0;
            for(auto block:a){
                if(block.population){
                    I cutoff=std::lower_bound(ends,ends+stages,block.last)-ends;
                    for(I b=0;b<cutoff;++b){
                        gap[b]=std::max(gap[b],rank+block.population-1-left[b]);
                        left[b]=rank;++occupied[b];
                    }
                }
                rank+=block.population;
                hash=(hash^((W(block.last)<<32)|block.population))*1099511628211ULL;
            }
            if(rank!=m)return 1;
            for(I j=0;j<stages;++j){
                W* row=output+(((w*4+d)*stages+j)*4);
                row[0]=std::max(gap[j],m-left[j]);
                row[1]=occupied[j];row[2]=a.size();row[3]=hash;
            }
            for(size_t i=0;i<a.size()/2;++i){
                auto l=a[2*i],r=a[2*i+1];
                a[i]={l.population+r.population,std::max(l.last,r.last)};
            }
            if(a.size()%2)a[a.size()/2]=a.back();
            a.resize((a.size()+1)/2);
        }
    }
    return 0;
}
