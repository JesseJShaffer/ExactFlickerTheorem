#include "pulse_bank.hpp"
#include <map>

// Coordinate (d,v) projects to offset dv-L. Signs and tier endpoints computed on d only.
struct Column {
    int phase=1, rank=0, lo=62, hi=-1;
    std::array<int,9> prime{};
    void add(int p, int j) {
        assert(rank<9);
        prime[rank++]=p;
        lo=std::min(lo,j); hi=std::max(hi,j);
        if(j>0)phase=-phase;
    }
};
struct Local {
    int H=1,E=1,S=1,h=0,g=0,under=1;
    std::array<int,6> tier={1,1,1,1,1,1};
};
std::map<std::array<int,5>,Z> patterns;
Z power(Z v,int k,Z stop) {
    Z t=1;
    for(int j=0;j<k;++j){if(t>stop/v)return stop+1;t*=v;}
    return t;
}
void read_grid(int n,const vector<int>& src){
    const Z L=Z(n)*n,U=L+2*n;
    vector<int> root;
    vector<Z> tip;
    int b=1;
    for(int j=1;j<=30;++j){
        int r=1;
        for(;power(r+1,2*j+1,U)<=U;++r){}
        if(j==3)b=r;
        if(r==1)break;
        root.push_back(r);
        Z t=power(r,2*j+1,U);
        if(t>L)tip.push_back(t);
    }
    int z=root[0];
    auto tier=[&](int d){int k=0; for(int r:root){if(d>r)break;++k;}
        // Store the first six tiers and use checked one-byte offsets for the rest.
        return k;};
    vector<int> tail(n+1);
    vector<Column> label(n+1);
    for(int d=1;d<=n;++d)tail[d]=d;
    vector<int> head(2*n+1);
    for(int p:src){
        if(p>z)break;
        if(p<=b)for(Z v=L/p+1;v<=U/p;++v)head[v*p-L]=1;
        for(int u=1;u<=n/p;++u) {
            int d=u*p; Z a=p;
            for(int k=0;k<25 && pulse(a*p,d);++k)a*=p;
            tail[d]/=a;label[d].add(p,tier(a));
        }
    }
    vector<Local> marks(2*n+1);
    vector<std::array<int8_t,16>> more(2*n+1);
    for(int d=2;d<=n;++d) {
        auto& r=label[d];
        if(tail[d]>1){assert(tail[d]>z);r.add(tail[d],0);}
        for(Z v=L/d+1;v<=U/d;++v){
            int i=int(d*v-L);
            bool keep=true;
            for(int j=0;j<r.rank;++j)if(pulse(r.prime[j],v)){keep=false;break;}
            if(!keep)continue;
            Local& m=marks[i]; int e=(r.rank%2)?-1:1;
            ++m.H; m.E+=e; m.S+=r.phase;
            if(r.rank==1){if(r.lo)m.h++;else m.g++;}
            if(r.lo>0)m.under+=e;
            if(r.lo==r.hi){
                if(r.lo<6)m.tier[r.lo]+=e;
                else { assert(r.lo<22); auto &u=more[i][r.lo-6];
                    assert(-120<u && u<120); u+=e; }
            }
        }
    }
    // Independent reference, after the complete column read.
    vector<int> w(2*n+1),low(2*n+1),inside(2*n+1);
    vector<Z> left(2*n+1);
    for(int i=1;i<=2*n;++i)left[i]=L+i;
    for(int p:src){
        if(p>n)break;
        for(Z v=L/p+1;v<=U/p;++v){
            int i=int(v*p-L); Z a=p;left[i]/=p;
            for(int j=0;j<60 && pulse(p,left[i]);++j){a*=p;left[i]/=p;}
            ++w[i]; low[i]+=a<=z; inside[i]+=a<=n;
        }
    }
    Z p=0,single=0,erased=0,off=0,noColor=0,odd=0,deeper=0,mid=0,remove=0;
    Z gone=0,even=0,alt=0;
    Z A=0,bill=0,paired=0,miss=0,energy=0,strip=0,fifth=0,negative=0,six=0,flat=0;
    for(int i=1;i<=2*n;++i){
        auto m=marks[i];int r=w[i]+(left[i]>1),h=m.h,g=m.g,S=m.S,E=m.E,H=m.H;
        bool prime=!w[i];
        assert(H==(1<<(r-1)) && low[i]==h && inside[i]==h+g);
        assert(2*m.under==S+E && m.tier[0]==1-g);
        assert(!E || ((r%2) && (r==1||h+g==r)));
        Z product=1; int zeros=0;
        for(int j=0;j<=int(root.size());++j) {
            int v=j<6?m.tier[j]:1+more[i][j-6];
            product*=v; zeros+=v==0;
        }
        assert(product==int(r==1));
        assert(zeros==0 || product==0);
        bool cut=std::find(tip.begin(),tip.end(),L+i)!=tip.end();
        assert((!cut)*product==int(prime));
        if(!prime) gone+=(!cut)*product;
        if(r%2==0)even+=2*(!cut)*product;
        p+=prime; single+=r==1; erased+=cut; remove+=cut&&r>1;
        off+=E!=int(r==1); noColor+=int(E!=0)!=int(r==1);
        odd+=E!=0 && r==3; deeper+=E!=0 && r>=7;
        int plus=(1-g)*m.under;
        assert(plus==(h==r ? E : int(r==1)));
        mid+=plus!=int(r==1);
        if(head[i])continue;
        patterns[{H,h,g,S,E}]++;
        int a=(2+2*h-H)*S;
        assert((14+H-6*(h+g))*E==15*int(r==1));
        assert(a+4*(h==5)*S==int(r==1));
        assert(plus==int(r==1)+(h==5)*S);
        assert(a+4*plus==5*int(r==1));
        assert((h!=5)||(S>=0 && S<=6));
        if((L+i==power(z,3,U)) || (L+i==power(root[1],5,U)))continue;
        if(r%2==0)alt+=2*a;
        ++A;bill+=a;paired+=plus;miss+=a<0;fifth+=(h==5)*S;
        energy+=E*E;strip+=E;negative+=E<0;six+=r==6;
        flat+=(14+H-6*(h+g))*S!=15*int(prime);
    }
    std::printf("S %d",n);
    for(Z t:{p,single,erased,remove,off,noColor,odd,deeper,mid,A,bill,paired,miss,fifth,energy,strip,negative,six,flat,gone,even,alt})
        std::printf(" %lld",(long long)t);
    std::printf("\n");
}
int main(){
    auto p=generate(2000000);
    for(int n=30;n<=3500;++n)read_grid(n,p);
    for(int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000})read_grid(n,p);
    for(auto& a:patterns){std::printf("R");for(int s:a.first)std::printf(" %d",s);
        std::printf(" %lld\n",(long long)a.second);}
}
