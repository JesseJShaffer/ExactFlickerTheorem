#include "../CrescentGrid/pulse_bank.hpp"
using Row=std::array<Z,3>;
struct Entry {
    unsigned char reject=0,early=0,depth=0,small=0;
    unsigned char streak=0,pairs=0,fours=0;
    int last=0;
};
// The products are never formed at arbitrary sizes. Only an active
// bundle divides an actual address. Its largest label arrives last.
void run(int n,const vector<int>& bank) {
    Z b=1,s=1,L=Z(n)*n,U=L+2*n;
    for(; (b+1)*(b+1)*(b+1)<=n; ++b) {}
    for(; (s+1)*(s+1)<=n; ++s) {}
    vector<Entry> grid(2*n+1);
    vector<Z> co(2*n+1);
    for(int i=1;i<=2*n;++i)co[i]=L+i;
    int idx=0;
    for(int p:bank) {
        ++idx;
        if(p>n)break;
        for(Z u=L/p+1;u<=U/p;++u) {
            Z x=p*u;
            auto& r=grid[x-L];
            if(p<=b){r.small=1;continue;}
            if(r.small)continue;
            assert(pulse(p,x));
            int k=x%12==1?5:x%12;
            assert(k==5||k==7||k==11);
            if(p<=s)++r.early;
            else if(p%12!=1&&p%12!=k)++r.reject;
            if(p<=s || (p%12!=1 && p%12!=k)) {
                r.streak = r.last+1==idx ? r.streak+1 : 1;
                r.last=idx;
                r.pairs += r.streak>=2;
                r.fours += r.streak>=4;
            }
            for(int i=0;i<6 && pulse(p,co[x-L]);++i){++r.depth;co[x-L]/=p;}
        }
    }
    Row dist[6]{}, touched[6]{}, cleared{},dups{},drop{},onlyLate{},adj2{},adj4{};
    for(int i=1;i<=2*n;++i) {
        auto a=grid[i];
        if(a.small)continue;
        const int d=a.depth+(co[i]>1), h=a.early+a.reject;
        assert(h<=d && d<=5);
        assert(a.early || a.reject<=2);
        int mult[]={1,d>1,2*(d%2==0)};
        Z choices[6]={1,0,0,0,0,0};
        for(int j=1;j<=h;++j)for(int k=j;k>=1;--k)choices[k]+=choices[k-1];
        for(int c=0;c<3;++c) {
            int w=mult[c];
            dist[h][c]+=w;
            for(int j=0;j<=5;++j)touched[j][c]+=choices[j]*w;
            adj2[c]+=a.pairs*w;
            adj4[c]+=a.fours*w;
            if(!h)cleared[c]+=w;
            if(!a.early && a.reject==2)dups[c]+=w;
            if(a.early)drop[c]+=w;
            if(!a.early)onlyLate[c]+=a.reject*w;
        }
    }
    std::printf("%d",n);
    for(auto& v:dist)for(auto x:v)std::printf(" %lld",(long long)x);
    for(auto& v:touched)for(auto x:v)std::printf(" %lld",(long long)x);
    for(auto& v:{cleared,dups,drop,onlyLate,adj2,adj4})for(auto x:v)std::printf(" %lld",(long long)x);
    std::puts("");
}
int main() {
    auto bank=generate(2000000);
    for(int n=30;n<=3500;++n)run(n,bank);
    for(int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000})run(n,bank);
}
