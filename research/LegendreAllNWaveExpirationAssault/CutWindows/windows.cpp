// Frozen low columns first. Independent full prime pulses are consulted only in audit.
#include "../CrescentGrid/pulse_bank.hpp"
#include <set>
using std::array;
Z raised(Z a,int k,Z U) {
    Z v=1;
    for(int j=0;j<k;++j){ if(v>U/a)return U+1; v*=a; }
    return v;
}
int lowerRoot(Z U,int k) {
    int a=1;
    for(; raised(a+1,k,U)<=U;++a) {}
    return a;
}
struct Point {
    int first=0,distinct=0;
    Z rest=0;
    bool bit=1, flat=1, late=0, potential=0, erased=0;
};
int rail(Z x) {
    const int t=x%12;
    return t==1?1:t==5?2:t==7?3:t==11?4:0;
}
struct Fold {
    int total=0,neg=0,chi=0,full=0,rawClear=0,railClear=0,railExact=0,restricted=0,covered=0,vacant=0;
    void read(const vector<Point>& a,int n,int k,int mode) {
        const Z L=Z(n)*n;
        for(int j=0;j<n;j+=k) {
            array<int,5> hit{},hat{},mask{},trail{};
            int odd=0,low=0;
            for(int i=j;i<std::min(n,j+k);++i){
                const auto& m=a[i];
                const Z x=L+2*i+1+(n&1);
                const int t=rail(x);
                const int weight=m.erased?0:mode==2?2*(m.distinct%2==0):mode==1?(m.first<=n):1;
                const bool b=(m.bit*weight)%2;
                hit[t]^=b;
                hat[t]^=(m.flat*weight)%2;
                mask[t]|=m.potential;
                trail[t]|=m.late;
                odd^=b;
                low^=b&&(x%4==1);
            }
            int tri=hit[2]^hit[4],cnt=0,cover=0,free=0,clean=0,flat=0;
            for(int t=0;t<5;++t){
                cnt+=hit[t];
                cover|=mask[t];
                if(!mask[t])assert(hit[t]==hat[t]);
                free+=hat[t]&&!mask[t];
                clean+=hit[t]&&!trail[t];
                flat+=hat[t];
            }
            total+=odd;
            neg+=tri+(odd^tri);
            chi+=low+(odd^low);
            full+=cnt;
            restricted+=flat;
            rawClear+=odd&&!cover;
            railClear+=free;
            railExact+=clean;
            covered+=cover;
            vacant+=(!cover && j+k<=n);
        }
        assert(total<=neg&&neg<=full&&railClear<=railExact&&railExact<=full);
    }
};
void sweep(int n,const vector<int>& bank) {
    int k=0;
    for(;(1LL<<(k+2))<=n;++k){}
    const int R=n/k+1,c=n-R;
    const Z L=Z(n)*n,U=L+2*n;
    vector<Point> a(n);
    for(int i=0;i<n;++i){a[i].first=n+1; a[i].rest=L+2*i+1+(n&1);}
    for(int e=3;e<55;e+=2){
        int t=lowerRoot(U,e);
        if(t<=2)break;
        Z y=raised(t,e,U);
        if(L<y && !pulse(2,y)) a[(y-L-1)/2].erased=true;
    }
    // Phase-only envelope. An odd late pair has d=N-h and u=N+h+2*delta.
    int poss=0;
    for(int h=n%2?0:1;h<R;h+=2){
        int d=n-h;
        const Z front=Z(h)*h/(2*d)+1;
        for(Z delta=front;delta<=front+1;++delta){
            Z off=2*d*delta-Z(h)*h;
            assert(off>0);
            if(off>2*n)continue;
            Z x=L+off,u=n+h+2*delta;
            assert(x==d*u && x+(h+delta)*(h+delta)==(n+delta)*(n+delta));
            assert((u-d)*Z(d+u)==u*u-Z(d)*d);
            if(x+2*d<=U) {
                assert(delta<= (Z(R)*R-1)/(2*(c+1)));
                assert((h+delta+1)*(h+delta+1)>delta*(2*n+delta));
            } else assert(x==d*(2*((U-d)/(2*d))+1));
            a[(off-1)/2].potential=true;
            ++poss;
        }
    }
    // Every d>c with more than one prime source is low here since 3*c>N.
    int base=0,late=0;
    vector<int> rem(n+1), cnt(n+1);
    std::iota(rem.begin(),rem.end(),0);
    for(int p:bank){
        if(p*p>n)break;
        if(p==2)continue;
        for(int u=1;u<=n/p;u+=2){
            int d=p*u;
            ++cnt[d];
            for(int j=0;j<30&&pulse(p,rem[d]);++j)rem[d]/=p;
        }
    }
    for(int d=3;d<=n;d+=2){
        cnt[d]+=(rem[d]>1);
        bool high=d>c&&cnt[d]==1;
        base+=high;
        for(Z u=L/d+1;u<=U/d;++u){
            if(pulse(2,u))continue;
            Z x=d*u;
            auto& m=a[(x-L-1)/2];
            if(d>c) {assert(m.potential); --poss;}
            if(std::gcd(Z(d),u)!=1)continue;
            if(d<=c)m.flat^=1;
            if(high) {
                assert(!m.late);
                m.late=true;
                late+=!m.erased;
            } else m.bit^=1;
        }
    }
    assert(poss==0);
    Fold physical;
    physical.read(a,n,k,0);
    // Independent bank reference, plus deletion and doubled even-support controls.
    for(int p:bank){
        if(p>n)break;
        if(p==2)continue;
        for(Z u=L/p+1;u<=U/p;++u){
            if(pulse(2,u))continue;
            auto& m=a[(p*u-L-1)/2];
            ++m.distinct;
            m.first=std::min(m.first,p);
            for(int j=0;j<55&&pulse(p,m.rest);++j)m.rest/=p;
        }
    }
    int K=0,P=0,wrong=0,twice=0;
    for(auto& m:a){
        if(m.erased){assert(m.first<=n); continue;}
        m.distinct+=m.rest>1;
        bool prime=m.first>n;
        assert((m.distinct==1)==prime&&m.bit==prime+m.late);
        assert(m.potential||m.flat==m.bit);
        K+=m.bit;P+=prime;wrong+=m.flat!=m.bit;
        twice+=2*(m.distinct%2==0)*int(m.bit);
    }
    Fold del,dup;
    del.read(a,n,k,1);
    dup.read(a,n,k,2);
    assert(physical.full<=K&&physical.railExact<=P&&del.full<=late&&del.railExact==0);
    assert(dup.full==0&&twice<=2*late);
    auto& f=physical;
    for(int v:{n,k,c,base,late,K,P,f.total,f.neg,f.chi,f.full,f.rawClear,f.railClear,
        f.railExact,f.restricted,wrong,del.full,del.railClear,dup.full,twice,f.covered,f.vacant})
        std::printf("%d ",v);
    std::puts("");
}
int main(){
    auto bank=generate(2000000);
    for(int n=30;n<=3500;++n)sweep(n,bank);
    for(int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000})sweep(n,bank);
}
