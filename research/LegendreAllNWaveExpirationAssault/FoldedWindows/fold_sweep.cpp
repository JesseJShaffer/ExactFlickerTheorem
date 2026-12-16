// The two nested quotient clocks determine every reading before the reference bank runs.
#include "../CrescentGrid/pulse_bank.hpp"

static int cube(Z x) {
    int n=1;
    for (; Z(n+1)*(n+1)*(n+1)<=x; ++n) {}
    return n;
}
static Z root(Z x) {
    Z lo=0, hi=2000001;
    for (int i=0;i<24 && lo+1<hi;i++) {
        Z m=(lo+hi)/2;
        if (m*m<=x) lo=m; else hi=m;
    }
    assert(lo*lo<=x && (lo+1)*(lo+1)>x);
    return lo;
}
static int unit_prefix(Z a) {
    return int(a-a/2-a/3+a/6);
}
static void run(int n,const vector<int>& ref) {
    Z L=Z(n)*n,U=L+2*n;
    int k=0,z=cube(U), b=int(root(z));
    for (;(1LL<<(k+2))<=n;++k) {}
    assert(Z(k)*k*k<=L && k<=z);
    vector<unsigned char> sf(z+1,1), lights(2*n,0);
    // Only the recursively generated bank through b is used for square scales.
    for (int p:generate(b))
        for (int m=p*p;m<=z;m+=p*p) sf[m]=0;
    for (int e=1;e<=z;e++) if (sf[e]) {
        int bits=4+(e<=k?2:0)+(e==1?1:0);
        for (int d=1;d<=n/e;d++) {
            Z m=Z(e)*e*d;
            for (Z u=L/m+1;u<=U/m;u++)
                lights[m*u-L-1]^=bits;
        }
    }
    int rays=0, price=0;
    for (int v=1;v<=z;v++) rays+=root(L/v)<root(U/v);
    for (int t=k+1;t<=n;t++)
        if (!pulse(2,t) && !pulse(3,t))
            price+=unit_prefix(U/(Z(t)*t))-unit_prefix(L/(Z(t)*t));

    // Full physical signatures for reference only. Include repeated prime powers.
    vector<Z> residual(2*n), ker(2*n,1);
    vector<unsigned char> support(2*n,0);
    std::iota(residual.begin(),residual.end(),L+1);
    for (int p:ref) {
        if (p>n) break;
        for (Z u=L/p+1;u<=U/p;u++) {
            int i=p*u-L-1;
            ++support[i];
            int v=0;
            for (;v<48 && pulse(p,residual[i]);v++) residual[i]/=p;
            assert(v>=1 && v<48);
            if (v%2) ker[i]*=p;
        }
    }
    int P=0,raw=0,fold=0,err=0,q=0;
    int rail[3]={},plain[3]={},deleted[3]={},doubled[3]={},single[3]={};
    for (int p:ref) {
        if (p>z) break;
        q+=root(L/p)<root(U/p);
    }
    for (int i=0;i<2*n;i+=2*k) {
        int mask[12]={},gone[12]={},even[12]={},all=0;
        for (int j=i;j<std::min(i+2*k,2*n);j++) {
            Z x=L+j+1;
            bool prime=support[j]==0;
            if (residual[j]>1) {++support[j];ker[j]*=residual[j];}
            int a=lights[j],r=int(x%12);
            assert(!prime || a==7);
            P+=prime; raw+=a&1; fold+=a>>2;
            if (!prime && (a&4)) {
                assert(ker[j]<=z && std::binary_search(ref.begin(),ref.end(),ker[j]));
                Z t=root(x/ker[j]);
                assert(ker[j]*t*t==x);
                ++err;
            }
            if (pulse(2,x) || pulse(3,x)) continue;
            if (!prime && (a&2)) {
                Z t=root(x/ker[j]);
                assert(t>k && ker[j]*t*t==x);
            }
            all^=a; mask[r]^=a;
            if (!prime) gone[r]^=a;
            if (!(support[j]%2)) even[r]^=a^a;
            for (int h=0;h<3;++h) single[h]+=(a>>h)&1;
        }
        for (int h=0;h<3;h++) {
            plain[h]+=(all>>h)&1;
            for (int r:{1,5,7,11}) {
                rail[h]+=(mask[r]>>h)&1; deleted[h]+=(gone[r]>>h)&1;
                doubled[h]+=(even[r]>>h)&1;
            }
        }
    }
    assert(err<=q && q<=rays && fold==P+err);
    assert(single[2]<=P+rays && single[1]<=P+price);
    assert(deleted[2]<=rays && deleted[1]<=price);
    std::printf("%d %d %d %d %d %d %d %d %d %d %d",n,k,z,b,P,raw,fold,err,q,rays,price);
    for (int h=0;h<3;h++) {
        assert(plain[h]<=rail[h] && rail[h]<=single[h] && !doubled[h]);
        std::printf(" %d %d %d %d %d",single[h],plain[h],rail[h],deleted[h],doubled[h]);
    }
    std::puts("");
}
int main() {
    const auto ref=generate(2000000);
    for (int n=30;n<=3500;++n) run(n,ref);
    for (int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000}) run(n,ref);
}
