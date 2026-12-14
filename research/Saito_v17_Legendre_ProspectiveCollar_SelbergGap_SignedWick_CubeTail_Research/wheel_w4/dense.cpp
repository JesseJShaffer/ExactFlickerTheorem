// Segmented least-factor census. The wheel-6 slots use two 16-bit prime indices per block of six.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using u64=uint64_t;
using u16=uint16_t;
struct PrimeTable {
    std::vector<bool> composite;
    std::vector<int> head{0};
    explicit PrimeTable(int limit):composite(limit+1) {
        composite[0]=composite[1]=true;
        for(int p=2;p<=limit;++p) {
            if(composite[p])continue;
            if(p<=262145) head.push_back(p);
            if(u64(p)*p<=unsigned(limit))
                for(int j=p*p;j<=limit;j+=p)composite[j]=true;
        }
    }
    bool prime(u64 x)const{
        if(x<composite.size())return !composite[x];
        for(int p:head) if(p>1) {
            if(u64(p)*p>x)return true;
            if(x%p==0)return false;
        }
        throw std::runtime_error("trial head exhausted");
    }
};
void generic(const PrimeTable& tab,int n,int w){
    const u64 L=u64(n)*n,U=L+2*n;
    std::vector<u16> least(2*n+1,0);
    for(unsigned i=1;i<tab.head.size();++i){
        const int p=tab.head[i]; if(p>n)break;
        u64 start=std::max(u64(p)*p,(L/p+1)*p);
        for(u64 m=start;m<=U;m+=p) if(!least[m-L])least[m-L]=i;
    }
    std::vector<int> values;
    for(int j=1;j<=2*n;j++)if(least[j] && std::gcd(L+j,u64(w))==1)
        values.push_back(tab.head[least[j]]);
    std::sort(values.begin(),values.end());
    int C=values.size(),q=values[(9*C+9)/10-1],tail=0,bad=0,cubes=0,upper=0;
    u64 first=0;
    for(int j=1;j<=2*n;j++)if(least[j] && std::gcd(L+j,u64(w))==1){
        int p=tab.head[least[j]];u64 m=L+j,p3=u64(p)*p*p;
        if(p<=q && p3<=L)continue;
        bool ge3=!tab.prime(m/p);
        if(p>q){++tail;if(ge3){++bad;if(!first)first=m;}}
        if(ge3 && p3>L){assert(p3==m);++cubes;}
        if(ge3 && p3>U)++upper;
    }
    std::cout<<n<<','<<w<<','<<q<<','<<C<<','<<tail<<','<<bad<<','<<first<<','<<cubes<<','<<upper<<'\n';
}
void wheel6(const PrimeTable& tab,int a,int b){
    const u64 start=u64(a)*a,end=u64(b+1)*(b+1)-1,origin=start/6;
    const int length=(end/6-origin+1)*2;
    std::vector<u16> least(length,0);
    for(unsigned id=3;id<tab.head.size();id++) {
        const u64 p=tab.head[id];if(p*p>end)break;
        u64 k=std::max(p,(6*origin+p-1)/p);
        for(int r:{1,5}) {
            const u64 k0=k+(r+6-k%6)%6,m=p*k0;
            for(int j=(m/6-origin)*2+(m%6==5);j<length;j+=2*p)
                if(!least[j])least[j]=id;
        }
    }
    std::vector<int> hist(tab.head.size(),0);
    // Number of physical addresses congruent to 1 or 5 modulo 6 through x.
    auto through=[&](u64 x)->int{return (x/6-origin)*2+(x%6>=1)+(x%6>=5);};
    for(int n=a;n<=b;++n){
        const u64 L=u64(n)*n,U=L+2*n;
        int beg=through(L),stop=through(U),C=0;
        for(int j=beg;j<stop;j++)if(least[j]){++hist[least[j]];++C;}
        int need=(9*C+9)/10,qid=0,upto=0;
        while(upto<need)upto+=hist[++qid];
        int bad=0,cubes=0,upper=0;
        u64 first=0;
        for(int j=beg;j<stop;j++){
            unsigned id=least[j];if(!id)continue;
            hist[id]=0;
            const u64 p=tab.head[id],p3=p*p*p;
            if(id<=unsigned(qid) && p3<=L)continue;
            const u64 m=(origin+j/2)*6+((j&1)?5:1);
            bool ge3=!tab.prime(m/p);
            if(id>unsigned(qid) && ge3){++bad;if(!first)first=m;}
            if(ge3 && p3>L){assert(p3==m);++cubes;}
            if(ge3 && p3>U)++upper;
        }
        std::cout<<n<<",6,"<<tab.head[qid]<<','<<C<<','<<C-upto<<','<<bad<<','<<first<<','<<cubes<<','<<upper<<'\n';
    }
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    std::ios::sync_with_stdio(false);
    int a=std::atoi(argv[1]),b=std::atoi(argv[2]),w=std::atoi(argv[3]);
    PrimeTable table(25000000);
    if(w==6){
        // Bound the resident working set independent of the height.
        for(int n=a;n<=b;) {
            int last=std::min(b,n+std::max(1,1500000/n));
            wheel6(table,n,last);n=last+1;
        }
    } else for(int n=a;n<=b;++n)generic(table,n,w);
}
