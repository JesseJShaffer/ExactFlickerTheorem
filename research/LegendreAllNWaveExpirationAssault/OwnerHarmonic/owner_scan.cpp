#include "../CrescentGrid/pulse_bank.hpp"
#include <fstream>

struct Slot { int v[5]={}; unsigned char size=0;};
using Row=std::array<Z,3>;
struct Price { Row hits{},diagonal{},shared{},shortCost{},longCost{},doublePower{},off2{}; };
void run(int n,int b,const vector<int>& bank){
    Z L=Z(n)*n,U=L+2*n;
    int nb=std::upper_bound(bank.begin(),bank.end(),n)-bank.begin();
    vector<Slot> a(2*n+1);
    vector<Z> left(2*n+1);
    for(int i=1;i<=2*n;++i)left[i]=L+i;
    for(int l=0;l<nb;++l){
        int p=bank[l];
        for(Z u=L/p+1;u<=U/p;++u){
            Z x=p*u;
            int i=x-L;
            assert(pulse(p,x));
            if(p<=b){left[i]=0;continue;}
            if(!left[i])continue;
            for(int h=0;h<5 && pulse(p,left[i]);++h){
                assert(a[i].size<5);
                a[i].v[a[i].size++]=l;
                left[i]/=p;
            }
        }
    }
    vector<vector<int>> row(nb);
    vector<Price> weight(nb);
    Row M{},prime{};
    for(int i=1;i<=2*n;++i){
        if(!left[i])continue;
        auto &s=a[i];
        int d=s.size+(left[i]!=1);
        assert(d>0&&d<=5);
        Row w{1,d!=1,2*(d%2==0)};
        for(int j=0;j<3;++j){
            M[j]+=w[j];
            if(d==1)prime[j]+=w[j];
        }
        if(d==1)continue;
        int l=s.v[0];
        int p=bank[l];
        Price &cost=weight[l];
        for(int j=0;j<3;++j){
            cost.hits[j]+=w[j];
            cost.diagonal[j]+=w[j]*w[j];
        }
        for(auto k:row[l]){
            auto &r=a[k];
            int h=r.size+(left[k]!=1);
            assert((i-k)%(2*p)==0);
            int lag=(i-k)/(2*p),q=0;
            for(int t=1;t<s.size;++t){
                int m=bank[s.v[t]];
                if(m==q || !pulse(m,lag))continue;
                assert(!q && Z(m)*p<n);
                q=m;
            }
            for(int j=0;j<3;++j){
                Z u=w[j]*(j==2?2*(h%2==0):1)*2;
                if(q)cost.shared[j]+=u;
                else if(lag<=4)cost.shortCost[j]+=u;
                else cost.longCost[j]+=u;
                if(p==q)cost.doublePower[j]+=u;
                if(h==2&&d==2)cost.off2[j]+=u;
            }
        }
        row[l].push_back(i);
    }
    std::printf("%d %d",n,b);
    for(auto t:{M,prime})for(Z w:t)std::printf(" %lld",(long long)w);
    for(int l=0;l<nb;++l){
        if(bank[l]<=b)continue;
        auto &v=weight[l];
        std::printf(" %d",bank[l]);
        for(auto t:{v.hits,v.diagonal,v.shared,v.shortCost,v.longCost,v.doublePower,v.off2})
            for(Z w:t)std::printf(" %lld",(long long)w);
    }
    std::puts("");
}
int main(){
    auto bank=generate(2000000);
    std::ifstream in(".work/cuts.txt");
    int n,b;
    for(int i=0;i<3480;++i){in>>n>>b;assert(in&&n<=2000000);run(n,b,bank);}
}
