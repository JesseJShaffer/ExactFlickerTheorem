#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <omp.h>
using U=std::uint64_t;
using Byte=std::uint8_t;
U root(U n) {
    if (!n)return 0;
    U v=U(1)<<((65-__builtin_clzll(n))/2);
    for(;;){U w=(v+n/v)/2;if(w>=v)return v;v=w;}
}
U power(U a,U e,U p) {
    U r=1;
    while(e){if(e&1)r=r*a%p;a=a*a%p;e>>=1;}
    return r;
}
struct Prime{U p,iroot;};
struct Ray{U low;std::vector<Byte> rank;};
std::vector<Prime> splitbank(U lim){
    std::vector<bool> composite(lim+1);
    std::vector<Prime> out;
    for(U p=2;p<=lim;++p)if(!composite[p]){
        if(p<=lim/p)for(U v=p*p;v<=lim;v+=p)composite[v]=true;
        if(p%4!=1)continue;
        U i=1;
        for(U z=2;i*i%p!=p-1;++z)i=power(z,(p-1)/4,p);
        out.push_back({p,i});
    }
    return out;
}
Ray ray(U k,U limit,const std::vector<Prime>& ps){
    const U kk=k*k,lo=kk>80?(kk-80+17)/18:0,base=lo+((lo+k)%2==0);
    Ray row{base,{}};
    if(base>limit)return row;
    row.rank.resize((limit-base)/2+1);
    for(auto pi:ps){
        U p=pi.p;
        if(k%p==0)continue;
        U r=k*pi.iroot%p;
        U first=std::max(base,p>8?p-8:0);
        for(U residue:{r,p-r}){
            U a=first+(residue+p-first%p)%p;
            if((a+k)%2==0)a+=p;
            if(a<p && a*a+kk<p*p)a+=2*p;
            if(a<=limit)
                for(U i=(a-base)/2; i<row.rank.size();i+=p)++row.rank[i];
        }
    }
    U rest=k;
    for(U q=2;q<=rest;++q)if(rest%q==0){
        while(rest%q==0)rest/=q;
        if(q==2)continue;
        U a=base+(q-base%q)%q;
        if((a+k)%2==0)a+=q;
        if(a<=limit)for(U i=(a-base)/2;i<row.rank.size();i+=q)row.rank[i]=255;
    }
    return row;
}
using Row=std::array<std::uint16_t,22>;
void writeRow(std::ofstream &f,const Row &row){
    for(U x:row){f.put(char(x&255));f.put(char(x>>8));}
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    U limit=std::stoull(argv[1]);
    if(!limit||limit>1000000)return 2;
    omp_set_num_threads(std::atoi(argv[4]));
    const auto ps=splitbank(limit);
    const U maxK=root(18*limit+80);
    std::vector<Ray> rays(maxK+1);
    #pragma omp parallel for schedule(dynamic,4)
    for(U k=1;k<=maxK;++k)rays[k]=ray(k,limit,ps);
    std::vector<Row> rows(limit+1);
    std::vector<U> firstEight(limit+1);
    #pragma omp parallel
    {
        std::vector<U> seen(limit/2+3);
        #pragma omp for schedule(dynamic,1024)
        for(U n=2;n<=limit;++n){
            const U low=n*n,hi=low+2*n;
            auto &row=rows[n];
            for(U j=0;j<=8;++j){
                const U a=n>=j?n-j:j-n;
                if(a>n)continue;
                const U aa=a*a,first=root(low-aa)+1,last=root(hi-aa);
                for(U k=first+((first+a)%2==0);k<=last;k+=2){
                    const Ray &rr=rays[k];
                    if(a<rr.low || (a-rr.low)%2)throw std::logic_error("unreachable ray slice");
                    U rank=rr.rank.at((a-rr.low)/2);
                    if(rank==255)continue;
                    if(rank>8)throw std::logic_error("rank exceeds product bound");
                    U m=aa+k*k,index=(m-low)/4;
                    if(j==0&&rank==0)++row[18];
                    ++row[19];
                    if(index>=seen.size())throw std::logic_error("shell offset exceeds storage");
                    if(seen[index]/16==n){
                        U count=++seen[index]%16;
                        row[20]+=(count==2);
                        row[21]=std::max<std::uint16_t>(row[21],count);
                        continue;
                    }
                    seen[index]=16*n+1;
                    row[21]=std::max<std::uint16_t>(row[21],1);
                    U mod=m%12;
                    if(mod!=1&&mod!=5)throw std::logic_error("inert divisor");
                    ++row[(mod==1?0:9)+rank];
                    if(rank==8 && (!firstEight[n] || m<firstEight[n]))firstEight[n]=m;
                }
            }
        }
    }
    std::ofstream fp(argv[2],std::ios::binary), evidence(argv[3]);
    for(U n=2;n<=limit;++n){
        writeRow(fp,rows[n]);
        if(firstEight[n])evidence<<n<<","<<firstEight[n]<<"\n";
    }
    if(!fp||!evidence) return 5;
}
