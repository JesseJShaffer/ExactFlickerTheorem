#include <sstream>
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
Ray ray(U k,U start,U limit,const std::vector<Prime>& ps){
    const U kk=k*k,lo=kk>80?(kk-80+17)/18:0,bottom=std::max(lo,start>8?start-8:0),base=bottom+((bottom+k)%2==0);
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
#include "../geometry/halo.hpp"
#include <map>
#include <set>
#include <tuple>
using I=std::int64_t;
using Span=std::pair<U,U>;
constexpr unsigned width[]={24,210,2310};
constexpr unsigned FIELDS=43;
using Row=std::array<unsigned,FIELDS>;
struct Local {
    U id=~U(0);I p=0,loss5=0,loss7=0,g5=0,g7=0;
    void flush(){g5+=std::max<I>(0,p-loss5/15);g7+=std::max<I>(0,p-loss7/28);p=loss5=loss7=0;}
    void add(U ix,U r){
        if(ix!=id){flush();id=ix;}
        p+=(r==0);loss5+=(r==4)+20*(r==7)+105*(r==8);loss7+=(r==6);
    }
};
struct Bands { U W,sub,first,last,subfirst,sublast;std::vector<Span> s;};
Bands ranges(U n){
    const U bases[]={1,2,6,30,210,2310,30030,510510};unsigned h=1;
    while(h<7&&bases[h+1]<=n)++h;
    U W=bases[h],sub=bases[h-1],l=n*n,b=(n+1)*(n+1),mid=l+n;
    U f=(l/W+1)*W,subf=(l/sub+1)*sub,lf=(b/W-1)*W,ls=(b/sub-1)*sub;
    U center=(mid/W)*W;if(mid-center>W-(mid-center))center+=W;
    if(center<=l)center+=W;
    auto halo=[&](U x,U H){return Span{std::max(l+1,x>=H?x-H:0),std::min(b,x+H+1)};};
    U r=root(n); auto pr=halo(mid,2*r);auto logH=halo::halfwidth(n);
    return {W,sub,f,lf,subf,ls,{{f,f+W},{subf,subf+sub},halo(center,2*r),
        halo(center,logH),halo(center,W/2),pr,halo(mid,4*r),{l+1,std::min(b,l+1+4*r)},
        {l+1,l+1+pr.second-pr.first},{l+1,b}}};
}
std::vector<U> bank(U n){
    std::vector<U> p;std::vector<bool> strike(n+1);
    for(U j=2;j<=n;++j)if(!strike[j]){p.push_back(j);if(j<=n/j)for(U m=j*j;m<=n;m+=j)strike[m]=true;}
    return p;
}
U sixth(U x,const std::vector<Prime>& ps){
    U residual=x,j=0;
    for(auto v:ps){U p=v.p;if(p>residual/p)break;if(residual%p==0){
        if(++j==6)return p;
        do{residual/=p;}while(residual%p==0);
    }}
    if(j==5&&residual>1)return residual;
    throw std::logic_error("sixth-source reconstruction");
}
bool deep(U n){return n<=16384||(n&(n-1))==0||n==1000000;}
void inspect(std::ostream& out,U n,const Bands& b,const std::vector<U>& hits,const std::vector<U>& primes,U firstBest,U subBest){
    std::vector<Span> seg=b.s;seg.emplace_back(firstBest,firstBest+b.W);seg.emplace_back(subBest,subBest+b.sub);
    U l=n*n;
    for(unsigned i=0;i<seg.size();++i){
        U a=seg[i].first,e=seg[i].second,L=e-a;
        U pp=0,phi=0,med=0,single=0,head=0,raw=0;
        U w=i==1||i==11?b.sub:b.W;
        auto h=std::upper_bound(primes.begin(),primes.end(),w==1?1:2);
        while(h!=primes.end() && w%*h==0)++h;
        U lasthead=w==1?1:*(h-1);
        const auto tailbeg=std::upper_bound(primes.begin(),primes.end(),std::max(lasthead,L));
        U available=0;
        if(tailbeg!=primes.end()){
            auto hi=std::upper_bound(tailbeg,primes.end(),n);
            if(hi>=tailbeg)for(auto it=tailbeg;it!=hi;++it)available+=*it%4==1;
        }
        auto it=std::lower_bound(hits.begin(),hits.end(),(a-l)*16);
        auto stop=std::lower_bound(it,hits.end(),(e-l)*16);
        for(;it!=stop;++it){
           U x=l+*it/16,r=*it%16; ++raw;
           if(std::gcd(x,w)>1){++head;continue;}++phi;
           if(r==0){++pp;continue;}
           bool medium=false;
           for(auto itp=h;itp!=primes.end()&&*itp<=L&&*itp<=n;++itp)
             if(*itp%4==1 && x%*itp==0){
                U q=*itp; if(q*(x/q)+x%q!=x)throw std::logic_error("source quotient");
                medium=true;break;
             }
           if(medium)++med;else ++single;
        }
        if(pp+med+single!=phi||single>available)throw std::logic_error("Klein layers");
        out<<n<<','<<i<<','<<a<<','<<e<<','<<w<<','<<raw<<','<<head<<','<<phi<<','<<med<<','<<single<<','<<available<<','<<pp<<'\n';
    }
}
int main(int argc,char**argv){
    if(argc!=7)return 2;
    U start=std::stoull(argv[1]),limit=std::stoull(argv[2]);bool detailed=std::stoi(argv[3]);
    if(start<2||limit<start||limit>3397170)return 3;
    omp_set_num_threads(2);
    const auto ps=splitbank(limit);
    const U maxK=root(18*limit+80);
    std::vector<Ray> rays(maxK+1);
    #pragma omp parallel for schedule(dynamic,4)
    for(U k=1;k<=maxK;++k)rays[k]=ray(k,start,limit,ps);
    std::vector<Row> rows(limit-start+1);std::vector<std::array<unsigned,4>> selections;
    if(detailed){selections.resize(limit-start+1);std::ifstream stream(argv[6],std::ios::binary);stream.read(reinterpret_cast<char*>(selections.data()),selections.size()*sizeof(selections[0]));if(!stream)throw std::logic_error("wave selectors truncated");}
    std::ofstream detail(argv[5]);auto psall=bank(limit);
    #pragma omp parallel
    {
      std::vector<unsigned> seen(limit/2+3);std::vector<U> hits;hits.reserve(8192);
      std::vector<unsigned> P;P.reserve(8192);
      #pragma omp for schedule(dynamic,256)
      for(U n=start;n<=limit;++n){
       auto& row=rows[n-start];U low=n*n,hi=low+2*n;hits.clear();
       for(U j=0;j<=8;++j){
        U a=n>=j?n-j:j-n;if(a>n)continue;
        U aa=a*a,first=root(low-aa)+1,last=root(hi-aa);
        for(U k=first+((first+a)%2==0);k<=last;k+=2){
         const Ray &rr=rays[k];if(a<rr.low||(a-rr.low)%2)throw std::logic_error("ray shape");
         U rank=rr.rank.at((a-rr.low)/2);if(rank==255)continue;
         U x=aa+k*k,idx=(x-low)/4;
         if(seen.at(idx)==n)continue;
         seen[idx]=n;if(rank>9)throw std::logic_error("rank exceeds product limit");
         ++row[rank];if(detailed)hits.push_back((x-low)*16+rank);
        }
       }
       if(!detailed)continue;
       std::sort(hits.begin(),hits.end());P.resize(hits.size()+1);P[0]=0;
       auto B=ranges(n);std::array<Local,3> loc{};
       std::vector<std::pair<U,U>> penalties;
       if(row[6]+row[7]+row[8]>=21)penalties.reserve(64);
       for(U j=0;j<hits.size();++j){
           U r=hits[j]%16,x=low+hits[j]/16;P[j+1]=P[j]+(r==0);
           for(unsigned a=0;a<3;++a)loc[a].add(x/width[a],r);
           if(r>=6&&row[6]+row[7]+row[8]>=21)penalties.emplace_back(x/B.W,sixth(x,ps));
       }
       for(unsigned j=0;j<3;++j){loc[j].flush();row[10+2*j]=loc[j].g5;row[11+2*j]=loc[j].g7;}
       std::sort(penalties.begin(),penalties.end());
       for(U j=0;j<penalties.size();){U e=j+1;while(e<penalties.size()&&penalties[e]==penalties[j])++e;row[40]+=(e-j)/21; j=e;}
       auto pos=[&](U x){return std::lower_bound(hits.begin(),hits.end(),(x-low)*16)-hits.begin();};
       auto count=[&](Span s)->unsigned{return P[pos(s.second)]-P[pos(s.first)];};
       for(unsigned i=0;i<B.s.size();++i)row[16+i]=count(B.s[i]);
       for(unsigned i=0;i<4;++i){
           U W=i%2?B.sub:B.W,a=(i%2?B.subfirst:B.first)+W*selections[n-start][i];
           if(a+W>(n+1)*(n+1))throw std::logic_error("selector escaped shell");
           row[28+i]=count({a,a+W});
       }
       U bestStart=B.first,subStart=B.subfirst;
       for(unsigned tier=0;tier<2;tier++){
           U w=tier?B.sub:B.W,a=tier?B.subfirst:B.first,last=tier?B.sublast:B.last;
           U best=0;auto prev=pos(a);
           for(U x=a;x<=last;x+=w){auto curr=pos(x+w);U val=P[curr]-P[prev];if(x==a||val>best){best=val;(tier?subStart:bestStart)=x;}prev=curr;}
           row[26+tier]=best;
       }
       if(deep(n)){
         std::ostringstream trace;inspect(trace,n,B,hits,psall,bestStart,subStart);
         #pragma omp critical
         {detail<<trace.str();}
       }
      }
    }
    std::ofstream out(argv[4],std::ios::binary);
    for(auto &r:rows)for(unsigned v:r)for(int j=0;j<4;++j)out.put(char(v>>(8*j)));
    if(!out||!detail)return 5;
}
