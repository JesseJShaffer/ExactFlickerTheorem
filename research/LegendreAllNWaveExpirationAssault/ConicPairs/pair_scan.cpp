#include "../CrescentGrid/pulse_bank.hpp"
// Independent prime-mark transpose. The input is the physical open square shell.
int chart(Z x) {
    int r=x%12;
    assert(r==1 || r==5 || r==7 || r==11);
    return r==7?1:r==11?2:0;
}
bool unit(Z x) {return !pulse(2,x) && !pulse(3,x);}
bool root(int k,Z p) {
    assert(p>3);
    return k==0?p%4==1:k==1?p%3==1:(p%4==1)==(p%3==1);
}
struct Tags {
    unsigned char miss[3]={0,0,0},rank=0,powers=0,small=0,contacts=0;
    void hit(Z p,int s,int height,int n) {
        assert(height>0);
        ++rank; powers+=height;
        for(int k=0;k<3;++k) miss[k]+=!root(k,p);
        small+=p<=s; contacts+=p<=n;
    }
    Z copies(int k) const {return miss[k]?0:Z(1)<<(rank-1);}
};
void scan(int n,const vector<int>& bank) {
    Z L=Z(n)*n, U=L+2*n;
    int s=1;
    for(;Z(s+1)*(s+1)<=n;++s) {}
    vector<Tags> tags(2*n+1);
    vector<Z> tails(2*n+1);
    for(int i=1;i<=2*n;i++) tails[i]=L+i;
    for(int p:bank) {
        if(p>n)break;
        if(p<=3)continue;
        for(Z u=L/p+1;u<=U/p;++u) {
            Z x=p*u;
            if(!unit(x)) continue;
            assert(pulse(p,x));
            auto &t=tails[x-L];
            int h=0;
            for(;h<63 && pulse(p,t);++h) t/=p;
            tags[x-L].hit(p,s,h,n);
        }
    }
    std::array<Z,20> a{};
    for(int i=1;i<=2*n;++i) {
        Z x=L+i;
        if(!unit(x))continue;
        Tags &t=tags[i];
        if(tails[i]>1) {
            assert(tails[i]>n && pulse(tails[i],x));
            t.hit(tails[i],s,1,n);
        }
        if(t.small)continue;
        assert(t.powers<4);
        Z f=t.copies(chart(x));
        a[0]+=t.powers==1;
        a[1]+=f;
        a[2]+=t.contacts*f;
        a[3]+=t.powers==1?0:(1-t.contacts)*f;
        a[4]+=t.powers%2?0:2*(1-t.contacts)*f;
        a[18]+=f*(t.contacts==2);
        a[19]+=f*(t.contacts==3);
    }
    for(int p:bank) {
        if(p>n) break;
        if(p<=s)continue;
        for(Z e=L/p+1;e<=U/p;++e) {
            Z x=p*e;
            if(!unit(e))continue;
            assert(n<e && pulse(p,x));
            const auto &t=tags[x-L];
            bool share=pulse(p,e);
            int k=chart(x), w=t.rank-!share;
            assert(w>=1);
            auto right=[&](int c) {
                int miss=t.miss[c]-(!share && !root(c,p));
                assert(miss>=0);
                return miss?Z(0):Z(1)<<(w-1);
            };
            Z left=root(k,p), re=right(k), f=left*re*(share?1:2);
            assert(f==t.copies(k));
            a[5]+=f;
            if(t.small)continue;
            a[6]+=f;
            a[7]+=2*left*re;
            a[8]+=2*right(chart(e));
            a[9]+=2;
            a[10]+=2*left;
            a[11]+=2*re;
            a[12]+=share*f;
            a[13]+=t.powers==2?f:0;
            a[14]+=t.powers==3?f:0;
            a[15]+=f==0 && right(chart(e))>0;
            a[16]+=f>0 && right(chart(e))==0;
            a[17]+=share;
        }
    }
    assert(a[6]==a[2] && a[6]+a[12]==a[7]);
    assert(a[6]==a[13]+a[14] && a[1]-a[2]==a[0]-a[18]-2*a[19]);
    assert(a[3]<=0 && a[4]==0);
    std::printf("%d",n);
    for(Z v:a)std::printf(" %lld",(long long)v);
    std::puts("");
}
int main() {
    auto bank=generate(2000000);
    for(int n=30;n<=3500;++n)scan(n,bank);
    for(int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000})scan(n,bank);
}
