// Emit exact physical bit words in increasing offset order. Reference bank is separate.
#include "../CrescentGrid/pulse_bank.hpp"

static int cube(Z x) {
    int n=1;
    for (; Z(n+1)*(n+1)*(n+1)<=x; ++n) {}
    return n;
}
static int root(Z x) {
    Z lo=0, hi=2000001;
    for (int i=0;i<24 && lo+1<hi;i++) {
        Z m=(lo+hi)/2;
        if (m*m<=x) lo=m; else hi=m;
    }
    assert(lo*lo<=x && (lo+1)*(lo+1)>x);
    return int(lo);
}
static void run(int n,const vector<int>& ref) {
    Z L=Z(n)*n,U=L+2*n;
    int z=cube(U),s=root(n),stride=(2*n+7)/8;
    vector<unsigned char> sf(n+1,1), bits(7*stride,0);
    // A mark from e<=z needs only the square bank through sqrt(z).
    for (int p:generate(s))
        for (int t=p*p;t<=n;t+=p*p) sf[t]=0;
    for (int e=1;e<=n;e++) if (sf[e]) {
        for (int d=1;d<=n/e;d++) {
            Z m=Z(e)*e*d;
            for (Z v=L/m+1;v<=U/m;v++) {
                int j=int(m*v-L-1);
                int k=j/8,mask=1<<(j%8);
                assert(j>=0 && j<2*n);
                if (e<=z) {
                    bits[k]^=mask;
                    if (m>2*s) bits[stride+k]^=mask;
                }
                bits[2*stride+k]^=mask;
                if (m>2*s) bits[3*stride+k]^=mask;
                if (e==1) bits[4*stride+k]^=mask;
                if (e<=z && m>s) bits[5*stride+k]^=mask;
            }
        }
    }
    // Audit only. No reference label or factor of the address enters the six outputs.
    for (int a:ref) {
        if (a>n) break;
        for (Z v=L/a+1;v<=U/a;v++) {
            int j=int(a*v-L-1);
            bits[6*stride+j/8]|=1<<(j%8);
        }
    }
    assert(fwrite(bits.data(),1,bits.size(),stdout)==bits.size());
}
int main() {
    auto ref=generate(2000000);
    for (int n=30;n<=3500;n++) run(n,ref);
    for (int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000}) run(n,ref);
}
