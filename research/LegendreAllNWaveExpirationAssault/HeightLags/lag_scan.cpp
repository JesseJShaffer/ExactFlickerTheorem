#include "../CrescentGrid/pulse_bank.hpp"
#include <fstream>
#include <map>

using Row=std::array<Z,3>;
struct State {
    int factors[5]={};
    int h=0;
    unsigned char blocked=0,powers=0;
};
struct Cell { Z x,u; int f,depth; };
int label(Z x){return x%12==7?1:x%12==11?2:0;}
int rail(Z x){return x%12==1?5:x%12;}
void run(int n,int b,const vector<int>& bank){
    Z L=Z(n)*n,U=L+2*n;
    int s=1;
    for(;(s+1)*(s+1)<=n;++s){}
    int nb=int(std::upper_bound(bank.begin(),bank.end(),n)-bank.begin());
    vector<State> slots(2*n+1);
    vector<Z> co(2*n+1);
    for(int i=1;i<=2*n;++i)co[i]=L+i;
    for(int p:bank){
        if(p>n)break;
        for(Z u=L/p+1;u<=U/p;++u){
            Z x=p*u;
            State& a=slots[x-L];
            if(p<=b){a.blocked=1;continue;}
            if(a.blocked)continue;
            assert(pulse(p,x)&&a.h<5);
            a.factors[a.h++]=p;
            for(int j=0;j<5&&pulse(p,co[x-L]);++j){++a.powers;co[x-L]/=p;}
        }
    }
    vector<std::array<vector<Cell>,3>> marks(nb);
    Row total{},G{},P{},F[3]{},early{},bad{},E2{},high{},L2{},L3{},V[6]{},skip30{};
    Z hiddenWidth=0;
    for(int i=1;i<=2*n;++i){
        auto& a=slots[i];
        if(a.blocked) continue;
        Z x=L+i;
        int d=a.powers+(co[i]>1);
        assert(d<=5);
        int mult[]={1,d>1,2*(d%2==0)};
        int shortCount=0,inert=0,h=0,factors[5]={};
        int t=label(x);
        for(int j=0;j<a.h;++j){
            int p=a.factors[j];
            if(p<=s){++shortCount;factors[h++]=p;}
            else if(p%12!=1&&p%12!=rail(x)){++inert; factors[h++]=p;}
        }
        int refund=0;
        for(int j=0;j<h;++j)for(int k=0;k<j;++k){
            Z cap=U/(Z(factors[j])*factors[k]);
            int r=2;
            for(int p:bank){
                if(p<=b || p==factors[j] || p==factors[k])continue;
                if(p>cap || p>n || r==5)break;
                if(p>s && (p%12==1 || p%12==rail(x)))continue;
                cap/=p;
                ++r;
            }
            assert(h<=r && 60%r==0);
            refund+=60/r;
        }
        Z choose[6]={1};
        for(int j=1;j<=h;++j)for(int k=j;k>0;--k)choose[k]+=choose[k-1];
        for(int c=0;c<3;++c){
            int w=mult[c];
            total[c]+=w; G[c]+=(!h)*w; P[c]+=(d==1)*w;
            early[c]+=shortCount*w; bad[c]+=inert*w;
            E2[c]+=shortCount*(shortCount-1)/2*w;
            high[c]+=(!shortCount)*inert*w;
            L2[c]+=(!shortCount && inert==2)*w;
            L3[c]+=(!shortCount && d==3)*w;
            skip30[c]+=refund*w;
            for(int j=0;j<=5;++j)V[j][c]+=choose[j]*w;
        }
        if(h)continue;
        assert(d<4 && (co[i]==1 || co[i]>n));
        assert(co[i]==1 || co[i]%12==1 || co[i]%12==rail(x));
        int f=1<<(a.h+(co[i]>1)-1);
        for(int c=0;c<3;++c)F[t][c]+=mult[c]*f;
        for(int j=0;j<a.h;++j){
            int p=a.factors[j];
            assert(s<p && n<x/p);
            int idx=int(std::lower_bound(bank.begin(),bank.end(),p)-bank.begin());
            marks[idx][t].push_back({x,x/p,f,d});
        }
    }
    std::array<std::map<int,Row>,3> bins;
    Row Qall{},top{},first{},same{},flip{};
    for(int i=0;i<nb;++i){
        int p=bank[i];
        for(int t=0;t<3;++t){
            auto& arm=marks[i][t];
            int period=t==0?4:12;
            if(period*p>=2*n)assert(arm.size()<=1);
            for(auto x:arm)for(auto y:arm)if(x.x<y.x){
                assert((y.u-x.u)%period==0);
                int lag=(y.u-x.u)/period;
                assert(lag>=1 && 2*lag<=s && Z(lag)*period*p<2*n);
                assert((t!=0 || lag%3==0)==(x.x%12==y.x%12));
                assert(pulse(p,x.x)&&pulse(p,y.x)&&x.x==p*x.u&&y.x==p*y.u);
                ++hiddenWidth;
                int wt[]={1,x.depth>1&&y.depth>1,4*(x.depth%2==0 && y.depth%2==0)};
                for(int c=0;c<3;++c) {
                    if(p+1>2*F[t][c])continue;
                    Z w=Z(p+1)*2*x.f*y.f*wt[c];
                    bins[t][lag][c]+=w;
                    Qall[c]+=w;
                    if(lag==1) first[c]+=w;
                    if(p>n/8)top[c]+=w;
                    (x.x%12==y.x%12?same:flip)[c]+=w;
                }
            }
        }
    }
    std::printf("%d %d %d %lld",n,b,s,(long long)hiddenWidth);
    for(const auto& a:{total,G,P,early,bad,E2,high,L2,L3,skip30,F[0],F[1],F[2],Qall,first,top,same,flip})
        for(Z v:a)std::printf(" %lld",(long long)v);
    for(auto a:V)for(Z v:a)std::printf(" %lld",(long long)v);
    for(int t=0;t<3;++t)for(auto [lag,a]:bins[t]){
        std::printf(" %d %d",t,lag);
        for(Z v:a)std::printf(" %lld",(long long)v);
    }
    std::puts("");
}
int main(){
    auto bank=generate(2000000);
    std::ifstream in(".work/cuts.txt");
    int n,b;
    for(int i=0;i<3480;++i){in>>n>>b;assert(in&&n<=2000000);run(n,b,bank);}
}
