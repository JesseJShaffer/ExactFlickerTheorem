// Keep the promoted physical shell and pulse operations. Independently walk the
// two sets of short factors, including the ones the conic chart cannot see.
#include "../CrescentGrid/pulse_bank.hpp"
using Row=std::array<Z,3>;
struct Marks {
    int early=0,inert=0,split=0,depth=0,multi=0,small=0;
};
int rail(Z x) {
    int r=x%12;
    assert(r==1||r==5||r==7||r==11);
    return r==1 ? 5:r;
}
void test(int n,const vector<int>& bank) {
    Z b=1,s=1,L=Z(n)*n,U=L+2*n;
    for(; (b+1)*(b+1)*(b+1)<=n; ++b) {}
    for(; (s+1)*(s+1)<=n; ++s) {}
    vector<Marks> grid(2*n+1);
    vector<Z> co(2*n+1);
    for(int i=1;i<=2*n;++i)co[i]=L+i;
    for(int p:bank) {
        if(p>n)break;
        for(Z u=L/p+1;u<=U/p;++u) {
            const Z x=Z(p)*u;
            assert(pulse(p,x));
            auto& v=grid[x-L];
            if(p<=b) {v.small=1;continue;}
            if(v.small)continue;
            int h=0;
            for(;h<62&&pulse(p,co[x-L]);++h)co[x-L]/=p;
            assert(h>0 && !pulse(p,co[x-L]));
            v.depth+=h;
            v.multi+=h>1;
            if(p<=s)++v.early;
            else if (p%12==1||p%12==rail(x))++v.split;
            else ++v.inert;
        }
    }
    Row M{},R{},Lraw{},I{},Iall{},J{},reps{},K{},P{},F{},B{},bad{},H{},H0{};
    for(int i=1;i<=2*n;++i) {
        const auto a=grid[i];
        if(a.small)continue;
        const Z x=L+i,tail=co[i];
        assert(tail==1||tail>n);
        const int d=a.depth+(tail>1);
        assert(1<=d&&d<6);
        Row weight{1,d>1,2*(d%2==0)};
        for(int c=0;c<3;++c) {
            const int w=weight[c];
            M[c]+=w;
            Lraw[c]+=w*a.early;
            Iall[c]+=w*a.inert;
            if(a.early)continue;
            const int ext=tail>1&&tail%12!=1&&tail%12!=rail(x);
            const int sig=a.split-a.inert;
            const int z=a.split+a.inert;
            const int f=ext||a.inert ? 0:1<<(z+(tail>1)-1);
            assert(d<=3 && (z==0)==(d==1) && (!f)==(a.inert>0));
            assert(f==1+sig-a.multi);
            R[c]+=w;
            I[c]+=w*a.inert;
            J[c]+=w*a.split;
            K[c]+=w*(d==3&&z==1);
            P[c]+=w*(d==1);
            F[c]+=w*f;
            B[c]+=w*f*z;
            bad[c]+=w*(!f);
            reps[c]+=w*a.multi;
            H[c]+=w*z;
            H0[c]+=w*(a.inert!=0?1:z);
        }
    }
    std::printf("%d",n);
    for(auto& r:{M,R,Lraw,I,Iall,J,reps,K,P,F,B,bad,H,H0})
        for(auto v:r)std::printf(" %lld",(long long)v);
    std::puts("");
}
int main() {
    auto bank=generate(2000000);
    for(int n=30;n<=3500;++n)test(n,bank);
    for(int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000})test(n,bank);
}
