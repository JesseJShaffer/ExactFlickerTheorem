#include "../CrescentGrid/pulse_bank.hpp"


using Large=std::array<unsigned,6>;
Large power(unsigned n,int k) {
    Large result{};
    result.back()=1;
    for(int j=0;j<k;++j){
        std::uint64_t carry=0;
        for(int a=5;a>=0;--a){
            carry+=std::uint64_t(n)*result[a];
            result[a]=unsigned(carry);
            carry>>=32;
        }
        assert(!carry);
    }
    return result;
}
using Row=std::array<Z,3>;
struct Mark {
    int factors[5]={};
    unsigned char blocked=0,h=0,depth=0;
};
int cutoff(int n){
    int b=1;
    const auto goal=power(n,7);
    for(int i=1;i<=n && power(i,19)<=goal;++i)b=i;
    return b;
}
void run(int n,const vector<int>& bank) {
    int b=cutoff(n);
    Z L=Z(n)*n,U=L+2*n;
    vector<Mark> marks(2*n+1);
    vector<Z> co(2*n+1);
    vector<int> idx(n+1);
    vector<int> support;
    for(int i=1;i<=2*n;++i)co[i]=L+i;
    for(int p:bank) {
        if(p>n)break;
        if(p>b){idx[p]=int(support.size());support.push_back(p);}
        for(Z u=L/p+1;u<=U/p;++u){
            Z x=p*u;
            auto& a=marks[x-L];
            if(p<=b){a.blocked=1; continue;}
            if(a.blocked)continue;
            assert(a.h<5 && pulse(p,x));
            a.factors[a.h++]=p;
            for(int j=0;j<6 && pulse(p,co[x-L]);++j){++a.depth;co[x-L]/=p;}
        }
    }
    Row V[6]{}, hist[6]{}, lim[6]{}, birth[6]{}, adj{}, longPair{};
    vector<Row> columns(support.size());
    for(int i=1;i<=2*n;++i){
        const auto& a=marks[i];
        if(a.blocked)continue;
        int h=a.h,d=a.depth+(co[i]>1);
        assert(h<=d && d<=5);
        int mult[]={1,d>1,2*(d%2==0)};
        Z choices[6]={1};
        for(int j=1;j<=h;++j)for(int k=j;k>0;--k)choices[k]+=choices[k-1];
        for(int c=0;c<3;++c){
            hist[h][c]+=mult[c];
            for(int j=0;j<=5;++j)V[j][c]+=mult[c]*choices[j];
        }
        for(int j=0;j<h;++j){
            int p=a.factors[j];
            for(int c=0;c<3;++c){
                columns[idx[p]][c]+=mult[c];
            }
            for(int k=0;k<j;++k){
                int q=a.factors[k];
                Z mask=Z(p)*q,remain=U/mask;
                assert(pulse(mask,L+i));
                int cap=2,kcap=2;
                for(Z r=remain;r>b && cap<5;r/=(b+1))++cap;
                for(int t:support){
                    if(t==p||t==q)continue;
                    if(t>remain || kcap>=5)break;
                    remain/=t;
                    ++kcap;
                }
                assert(h<=kcap && kcap<=cap);
                for(int c=0;c<3;++c){
                    adj[c]+=(idx[p]==idx[q]+1)*mult[c];
                    longPair[c]+=(mask>n)*mult[c];
                    lim[cap][c]+=mult[c]; birth[kcap][c]+=mult[c];
                }
            }
        }
    }
    std::printf("%d %d",n,b);
    for(auto& a:{hist,V,lim,birth})for(int j=0;j<=5;++j)
        for(Z v:a[j])std::printf(" %lld",(long long)v);
    for(auto& a:{adj,longPair})for(Z v:a)std::printf(" %lld",(long long)v);
    for(size_t j=0;j<columns.size();++j){
        std::printf(" %d",support[j]);
        for(Z v:columns[j])std::printf(" %lld",(long long)v);
    }
    std::puts("");
}
int main() {
    auto bank=generate(2000000);
    for(int n=30;n<=3500;++n)run(n,bank);
    for(int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000})run(n,bank);
}
