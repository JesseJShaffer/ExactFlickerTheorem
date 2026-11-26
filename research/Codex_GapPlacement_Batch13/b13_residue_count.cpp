#include <vector>
#include <algorithm>
#include <numeric>
#include <cmath>
#include <cstdint>
using I=int64_t;using U=uint32_t;
// Aggregate prime cardinalities per progression by quotient-table Eratosthenes.
// Only counts are represented, never colors of individual cofactor slots.
extern "C" void progression_pi(I x,I M,const U* ps,I np,I* out){
    if(x<2)return;
    std::vector<I> unit,id(M,-1);
    for(I r=1;r<M;++r)if(std::gcd(r,M)==1){id[r]=unit.size();unit.push_back(r);}
    I dim=unit.size(),root=std::sqrt(x);
    while((root+1)*(root+1)<=x)++root;
    while(root*root>x)--root;
    std::vector<I> v,small(root+1),large(root+1);
    for(I l=1;l<=x;){I n=x/l,index=v.size();v.push_back(n);
        (n<=root?small[n]:large[x/n])=index;l=x/n+1;}
    auto at=[&](I n){return (n<=root?small[n]:large[x/n])*dim;};
    std::vector<I> count(v.size()*dim);
    for(size_t j=0;j<v.size();++j)
        for(I k=0;k<dim;++k)count[j*dim+k]=(v[j]+M-unit[k])/M-(unit[k]==1);
    for(I j=0;j<np;++j){
        I p=ps[j];if(p*p>x)break;if(M%p==0)continue;
        I base=at(p-1);
        std::vector<I> perm;
        for(I r:unit)perm.push_back(id[r*p%M]);
        for(size_t i=0;i<v.size() && v[i]>=p*p;++i){
            I s=at(v[i]/p);
            for(I k=0;k<dim;++k)count[i*dim+perm[k]]-=count[s+k]-count[base+k];
        }
    }
    for(I k=0;k<dim;++k)out[unit[k]]=count[k];
    for(I j=0;j<np&&ps[j]<=M;++j)if(M%ps[j]==0&&ps[j]<=x)++out[ps[j]%M];
}
