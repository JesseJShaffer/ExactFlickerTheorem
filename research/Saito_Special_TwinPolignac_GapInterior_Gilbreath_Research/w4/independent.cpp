// Independent odd-address segmented sieve. Packed bits store odd composite flags.
// The second receiver pairs primes by shifted bit intersections, including shell seams.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using u64=uint64_t;
static vector<int> divisors;
static void generate_base(int cap){
    divisors.push_back(2);
    for(int n=3;n<=cap;n+=2){
        bool keep=true;for(int d:divisors){if(d>n/d)break;if(n%d==0){keep=false;break;}}
        if(keep)divisors.push_back(n);
    }
}
struct Odds{
    u64 first,last;
    vector<u64> bits;
    Odds(u64 lo,u64 hi):first(lo|1),last(hi),bits(((hi-first)/2+1+63)/64+1,~u64(0)){
        if(first==1)bits[0]&=~u64(1);
        for(int p:divisors){
            if(p==2)continue;
            if((u64)p*p>hi)break;
            u64 start=max<u64>((u64)p*p,((first+p-1)/p)*p);
            if(!(start&1))start+=p;
            for(u64 j=(start-first)/2;j<=(last-first)/2;j+=p)bits[j/64]&=~(u64(1)<<(j%64));
        }
        size_t size=(last-first)/2+1;
        if(size%64)bits[size/64]&=(u64(1)<<(size%64))-1;
        fill(bits.begin()+(size+63)/64,bits.end(),0);
    }
    u64 word(size_t odd_index)const{
        size_t i=odd_index/64,s=odd_index%64;
        return (bits[i]>>s)|(s?bits[i+1]<<(64-s):0u);
    }
};
static void shells(const char* file){
    constexpr int limit=100000,step=96;
    vector<array<int,3>> ans(limit+1);
    #pragma omp parallel for schedule(dynamic,1)
    for(int b=10;b<=limit;b+=step){
        int e=min(limit,b+step-1);
        Odds bo((u64)b*b+1,(u64)(e+1)*(e+1)-1);
        for(int n=b;n<=e;++n){
            u64 l=((u64)n*n+1)|1,h=(u64)n*n+2*n;
            // For d=4, p,p+4 prime at this scale exclude p+2 by mod 3.
            // For d=6 explicitly veto both interior odd slots.
            size_t offset=(l-bo.first)/2;
            int count=(h-l)/2+1;
            for(int z=0;z<count;z+=64){
                u64 a=bo.word(offset+z), next[3];
                for(int j=0;j<3;++j){
                    int take=min(64,count-z-j-1);
                    u64 mask=take<=0?0:take==64?~u64(0):(u64(1)<<take)-1;
                    next[j]=take>0?bo.word(offset+z+j+1):0;
                    u64 hits=a&next[j]&mask;
                    if(j==2)hits&=~(next[0]|next[1]);
                    ans[n][j]+=__builtin_popcountll(hits);
                }
            }
        }
    }
    ofstream os(file);for(int n=10;n<=limit;++n)os<<n<<','<<ans[n][0]<<','<<ans[n][1]<<','<<ans[n][2]<<'\n';
}
static int lightcone(const vector<uint16_t>& gaps,size_t n){
    // n here counts gaps. Scale even tail values by 1/2. Exclude the left
    // singleton, which is checked along the protected boundary.
    constexpr int width=32768;int limit=128;
    while(true){
        int last_bad=0;
        #pragma omp parallel for reduction(max:last_bad) schedule(dynamic,1)
        for(size_t start=1;start<n;start+=width){
            size_t stop=min(n,start+width+limit);
            vector<uint16_t> v;v.reserve(stop-start);
            for(size_t i=start;i<stop;++i){assert(!(gaps[i]&1));v.push_back(gaps[i]/2);}
            for(int k=1;k<=limit&&!v.empty();++k){
                size_t count=min<size_t>(width,v.size());
                auto high=*max_element(v.begin(),v.begin()+count);
                if(high>1)last_bad=max(last_bad,k);
                if(start==1)assert(v[0]<=1);
                if(high<=1&&all_of(v.begin()+count,v.end(),[](unsigned t){return t<=1;}))break;
                for(size_t j=0;j+1<v.size();++j)v[j]=abs(int(v[j])-int(v[j+1]));
                v.pop_back();
            }
        }
        if(last_bad<limit)return last_bad+1;
        limit*=2;assert(limit<16384);
    }
}
static void identities(const char* file){
    constexpr int max=1000000000,span=1<<22;
    vector<int> ps;ps.reserve(51000000);ps.push_back(2);
    for(int lo=3;lo<=max;lo+=span){
        Odds a(lo,min(max,lo+span-1));
        for(size_t i=0;i<a.bits.size();++i){u64 w=a.bits[i];while(w){
            int t=__builtin_ctzll(w);ps.push_back(a.first+2*(64*i+t));w&=w-1;
        }}
    }
    ofstream os(file);
    vector<uint16_t> gaps;gaps.reserve(ps.size()-1);
    for(size_t j=1;j<ps.size();++j){int x=ps[j]-ps[j-1];assert(x<=65535);gaps.push_back(x);}
    for(int X:{1000,10000,100000,1000000,10000000,100000000,1000000000}){
        size_t points=upper_bound(ps.begin(),ps.end(),X)-ps.begin();
        os<<"lock "<<X<<' '<<points<<' '<<lightcone(gaps,points-1)<<' '<<*max_element(gaps.begin(),gaps.begin()+points-1)<<'\n';
    }
    // Each endpoint is consumed once. A rolling prefix histogram is copied at
    // the requested ceilings; both endpoints are in range and the left is >=5.
    int ds[4]={2,4,6,12};
    u64 hist[4][6]={},gapcount[211]={};
    size_t next=0;
    int marks[]={10000,100000,1000000,2000000,10000000,100000000,1000000000};
    auto emit=[&](int X){
        for(int i=0;i<4;++i){os<<"interior "<<X<<' '<<ds[i];for(auto c:hist[i])os<<' '<<c;os<<'\n';}
        for(int d=2;d<=210;d+=2)os<<"gap "<<X<<' '<<d<<' '<<gapcount[d]<<'\n';
    };
    for(size_t j=2;j<ps.size();++j){
        while(next<7&&ps[j]>marks[next])emit(marks[next++]);
        if(j>2&&ps[j]-ps[j-1]<=210)++gapcount[ps[j]-ps[j-1]];
        for(size_t i=j;i>2;){
            --i;int d=ps[j]-ps[i];if(d>12)break;
            for(int k=0;k<4;++k)if(ds[k]==d){
                size_t r=j-i-1;assert(r<6);++hist[k][r];
            }
        }
    }
    while(next<7)emit(marks[next++]);
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    generate_base(100001);
    string mode=argv[1];if(mode=="shells")shells(argv[2]);else if(mode=="tables")identities(argv[2]);else return 2;
}
