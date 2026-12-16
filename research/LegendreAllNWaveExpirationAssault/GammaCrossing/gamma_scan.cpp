#include "../CrescentGrid/pulse_bank.hpp"
// Loop on b. Both endpoints move monotonically, so only O(N) updates per form.
struct Entry {
    int cells=0, unit=0, contentLimit=0;
    unsigned char height=0, width=0;
};
Z square(Z m) {return m*m;}
void scan(int n, const vector<int>& least, const vector<int>& bank) {
    Z L=Z(n)*n, U=L+2*n;
    int s=1,z=1;
    for(;square(s+1)<=n;++s) {}
    for(;square(z+1)*(z+1)<=U;++z) {}
    vector<Entry> table(2*n+1);
    { // Independent through-N owner ledger from the recursively generated wave.
        vector<Z> tail(2*n+1);
        for(int i=1;i<=2*n;++i) tail[i]=L+i;
        for(int p:bank) {
            if(p>n) break;
            for(Z u=L/p+1;u<=U/p;++u) {
                Z x=p*u;
                assert(pulse(p,x));
                int i=int(x-L);
                ++table[i].width;
                for(int j=0;j<63 && pulse(p,tail[i]);++j) {
                    ++table[i].height;
                    tail[i]/=p;
                }
            }
        }
        for(int i=1;i<=2*n;++i) if(tail[i]>1) {
            assert(tail[i]>n && pulse(tail[i],L+i));
            ++table[i].height; ++table[i].width;
        }
    }
    for(int k:{1,3,-3}) {
        int lo=k>0?n:0, hi=lo;
        for(int b=1;b<=n;++b) {
            if(k>0) {
                for(;lo>0 && square(lo)+k*square(b)>L;--lo) {}
                for(;hi>0 && square(hi)+k*square(b)>U;--hi) {}
            } else {
                for(;lo<n && 3*square(b)-square(lo+1)>U;++lo) {}
                for(;hi<n && 3*square(b)-square(hi+1)>L;++hi) {}
            }
            for(int a=lo+1;a<=hi && (k==3 || a<b);++a) {
                Z x=k>0?square(a)+k*square(b):3*square(b)-square(a);
                assert(L<x && x<=U);
                int r=x%12;
                if(!(k==1?(r==1||r==5):(k==3?r==7:r==11))) continue;
                Entry& t=table[x-L];
                ++t.cells;
                // On the four unit rails common sources of x and 2ab are
                // exactly common sources of a and b. Read the first such source.
                int cut=n+1,v=b;
                for(int j=0;j<63 && v>1;++j) {
                    int p=least[v];
                    assert(p>1 && pulse(p,v));
                    if(pulse(p,a)) {cut=p;break;}
                    v/=p;
                }
                t.unit+=(cut>n);
                t.contentLimit=std::max(t.contentLimit,cut);
            }
        }
    }
    std::array<Z,22> sums{};
    for(int i=1;i<=2*n;++i) {
        auto t=table[i];
        int m=t.cells,f=t.unit;
        bool P=t.height==1, F=f>0, D=m>1, ok=F&&!D;
        assert(t.height && t.width && ok==P);
        if(F) assert(f==(1<<(t.width-1)));
        int r=(L+i)%12;
        int wt=2*int(t.height%2==0);
        Z row[]={P,m,f,m>0,F,D,F-D,F-(D && t.contentLimit>s),F-(D && t.contentLimit>z),
                 F*(2-m),m==1&&!F,(1-P)*(F-D),wt*(F-D),wt*(m==1),
                 P&&r==1,P&&r==5,P&&r==7,P&&r==11,
                 F&&t.width==1&&!P, (1-P)*ok, wt*ok, wt*(f==1)};
        static_assert(sizeof(row)==sizeof(sums));
        for(unsigned c=0;c<sums.size();++c) sums[c]+=row[c];
    }
    std::printf("%d",n);
    for(Z v:sums) std::printf(" %lld",(long long)v);
    std::puts("");
}
int main() {
    const int H=2000000;
    auto bank=generate(H);
    vector<int> least(H+1);
    for(int p:bank) for(int u=1;u<=H/p;++u)
        if(!least[u*p]) {assert(pulse(p,u*p));least[u*p]=p;}
    for(int n=30;n<=3500;++n) scan(n,least,bank);
    for(int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000})
        scan(n,least,bank);
}
