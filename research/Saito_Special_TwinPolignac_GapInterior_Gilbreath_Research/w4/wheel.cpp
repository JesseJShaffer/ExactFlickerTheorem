// Wheel-30 segmented sieve, square-window census and row-wise difference receiver.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using u64 = uint64_t;
constexpr int residues[8]={1,7,11,13,17,19,23,29};
int flags[30], offsets[30];
vector<int> base;
void init(){
    for(int i=0;i<8;++i){flags[residues[i]]=1<<i; offsets[residues[i]]=i;}
    constexpr int cap=100001;
    vector<bool> composite(cap+1);
    for(int p=2;p<=cap;++p)if(!composite[p]){
        base.push_back(p);
        if(p<=cap/p)for(int j=p*p;j<=cap;j+=p)composite[j]=true;
    }
}
struct Block{
    u64 start, end, first;
    vector<uint8_t> data;
    Block(u64 lo,u64 hi):start(lo),end(hi),first(lo/30),data(hi/30-first+1,255){
        if(first==0)data[0]&=~1;
        for(int p:base){
            if((u64)p*p>hi)break;
            if(p<=5)continue;
            u64 lower=max<u64>(p,(first*30+p-1)/p);
            int rm=lower%30;
            for(int s:residues){
                u64 q=lower+(s-rm+30)%30;
                u64 k=(q*p)/30-first;
                unsigned char mask=(unsigned char)~flags[(s*(p%30))%30];
                for(;k<data.size();k+=p)data[k]&=mask;
            }
        }
    }
    bool test(u64 n)const{
        if(n<start||n>end)return false;
        if(n==2||n==3||n==5)return true;
        return data[n/30-first]&flags[n%30];
    }
    template<class Visit> void each(Visit f)const{
        for(int p:{2,3,5})if(start<=(u64)p&&(u64)p<=end)f((u64)p);
        for(size_t i=0;i<data.size();++i){
            unsigned bits=data[i];u64 origin=(first+i)*30;
            while(bits){int j=__builtin_ctz(bits);bits&=bits-1;
                u64 n=origin+residues[j];if(n>=start&&n<=end)f(n);
            }
        }
    }
};
constexpr int MAXN=100000;
void shells(const string &out){
    vector<array<int,3>> cnt(MAXN+1);
    constexpr int batch=128;
    #pragma omp parallel for schedule(dynamic,1)
    for(int start=10;start<=MAXN;start+=batch){
        int stop=min(start+batch-1,MAXN),shell=start;
        u64 end=(u64)(shell+1)*(shell+1)-1,prev=0;
        Block seg((u64)shell*shell+1,(u64)(stop+1)*(stop+1)-1);
        seg.each([&](u64 p){
            while(p>end){++shell;end=(u64)(shell+1)*(shell+1)-1;prev=0;}
            // A square seam cannot be a prime at these N.
            assert(p>(u64)shell*shell && shell<=stop);
            switch(p-prev){case 2: ++cnt[shell][0];break;case 4:++cnt[shell][1];break;case 6:++cnt[shell][2];break;}
            prev=p;
        });
    }
    ofstream os(out);for(int n=10;n<=MAXN;++n)os<<n<<','<<cnt[n][0]<<','<<cnt[n][1]<<','<<cnt[n][2]<<'\n';
}
const int shifts[]={2,4,6,12,30,210};
struct Cell{u64 pair=0,gap=0;};
void tables(const string& out){
    constexpr uint32_t X=1000000000;
    Block a(0,X);vector<uint32_t> ps;ps.reserve(51000000);a.each([&](u64 n){ps.push_back(n);});
    ofstream os(out);
    const array<int,7> marks={1000,10000,100000,1000000,10000000,100000000,1000000000};
    array<size_t,7> sizes;array<int,7> locks{}, maxgap{};
    for(size_t j=0;j<marks.size();++j)sizes[j]=upper_bound(ps.begin(),ps.end(),marks[j])-ps.begin();
    vector<uint16_t> g(ps.size()-1);
    for(size_t i=0;i<g.size();++i){unsigned v=ps[i+1]-ps[i];assert(v<=65535);g[i]=v;}
    for(int h=0;h<7;++h)maxgap[h]=*max_element(g.begin(),g.begin()+sizes[h]-1);
    size_t remaining=g.size();
    // Barrier on an entire prefix closes every shorter descendant tail.
    for(int k=1;!locks[6];++k){
        assert(g[0]==1);
        uint16_t highest=0;size_t from=1;
        for(int h=0;h<7;++h){
            size_t limit=sizes[h]>(size_t)k+1 ? sizes[h]-k : 1;
            if(limit>from)highest=max(highest,*max_element(g.begin()+from,g.begin()+limit));
            if(!locks[h]&&highest<=2)locks[h]=k;
            from=limit;
        }
        if(!locks[6]){
            --remaining;
            for(size_t i=0;i<remaining;++i)g[i]=(uint16_t)abs(int(g[i+1])-int(g[i]));
        }
    }
    for(int h=0;h<7;++h)os<<"lock "<<marks[h]<<' '<<sizes[h]<<' '<<locks[h]<<' '<<maxgap[h]<<'\n';
    Cell census[2][6][3][4]={};
    int wlist[2]={30,210},classid[2][6][210];
    for(int k=0;k<2;++k){
        int w=wlist[k];vector<bool> squares(w);
        for(int r=0;r<w;++r)if(gcd(r,w)==1)squares[r*r%w]=true;
        for(int j=0;j<6;++j)for(int r=0;r<w;++r){
            int b=(r+shifts[j])%w;
            classid[k][j][r]=gcd(r,w)==1&&gcd(b,w)==1?int(squares[r])+int(squares[b]):-1;
        }
        for(int j=0;j<6;++j)for(int c=0;c<3;++c)os<<"class "<<w<<' '<<shifts[j]<<' '<<c<<' '<<count(classid[k][j],classid[k][j]+w,c)<<'\n';
    }
    for(size_t i=2;i<ps.size();++i){
        int p=ps[i],r0=p%30,r1=p%210;
        for(int j=0;j<6;++j){int d=shifts[j],q=p+d;
            if(q>(int)X||!a.test(q))continue;
            int parity=2*((p%4)/2)+(q%4)/2;
            for(int k=0;k<2;++k){
                int c=classid[k][j][k?r1:r0];if(c<0)continue;
                auto &row=census[k][j][c][parity];++row.pair;
                row.gap+=(i+1<ps.size()&&ps[i+1]==(uint32_t)q);
            }
        }
    }
    for(int k=0;k<2;++k)for(int j=0;j<6;++j)for(int c=0;c<3;++c)for(int t=0;t<4;++t){
        auto &u=census[k][j][c][t];os<<"joint "<<wlist[k]<<' '<<shifts[j]<<' '<<c<<' '<<t<<' '<<u.pair<<' '<<u.gap<<'\n';
    }
    for(int i=0;i<=10002;++i)os<<"p "<<ps[i]<<'\n';
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    init();string mode=argv[1];if(mode=="shells")shells(argv[2]);else if(mode=="tables")tables(argv[2]);else return 2;
}
