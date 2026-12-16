#include "../CrescentGrid/pulse_bank.hpp"
// Loop on b. Both endpoints move monotonically, so only O(N) updates per form.
struct Entry {
    int cells=0, unit=0, bottom=0;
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
                if(!table[i].bottom) table[i].bottom=p;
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

            }
        }
    }
    int b=1;
    for(;square(square(b+1))*(b+1)<=L;++b) {}
    std::printf("%d %d %d %d",n,b,s,z);
    for(int cut:{3,b,s,z}) {
        std::array<Z,23> sums{};
        for(int i=1;i<=2*n;++i) {
            const auto& t=table[i];
            if((t.bottom && t.bottom<=cut)||!(t.cells)) continue;
            Z m=t.cells,r=t.unit;
            bool P=t.height==1;
            if(r) assert(r==(1<<(t.width-1)));
            assert(P==(r>0 && m==1));
            if(cut==s) assert(t.height<4 && m<=4);
            if(cut==z) assert(t.height<3 && m<=2 && r==m);
            int wt=2*int(t.height%2==0);
            // OFF all cells including contracted ones. ON full factorial denominator.
            Z A=m*(2-m),B=r*(2-r);
            Z T=B+r*(r-1)*(r-2)/3;
            Z E=m==1 && !P,R=r==1 && !P;
            Z row[]={P,m,m*(m-1),E,A-E,r,r*(r-1),R,B-R,T-R,
                  (1-P)*(B-R),wt*(B-R), (1-P)*(A-E),wt*(A-E),
                  r==2,r==4,r>=8,m==3,r*(2-m),(1-P)*r*(2-m),wt*r*(2-m),r*(m-1),m>r&&r};
            assert(r*(2-m)<=P);
            if(cut==s) assert(T-R==P);
            for(unsigned c=0;c<sums.size();++c) sums[c]+=row[c];
        }
        for(Z v:sums) std::printf(" %lld",(long long)v);
    }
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
