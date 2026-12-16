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

    // Columns within each chart are the physical, prime-deleted and doubled even reads.
    using Row=std::array<int,9>;
    int nb=int(std::upper_bound(bank.begin(),bank.end(),n)-bank.begin());
    vector<Row> starts(nb),self(nb);
    Row initial{},live{},charged{};
    for(int i=1;i<=2*n;++i) {
        Z x=L+i;
        if(!unit(x))continue;
        Tags &t=tags[i];
        if(tails[i]>1) {
            assert(tails[i]>n && pulse(tails[i],x));
            t.hit(tails[i],s,1,n);
        }
        int k=chart(x),f=t.copies(k);
        for(int j=0;j<3;j++) {
            int w=f*(j==0?1:j==1?t.powers>1:2*(t.powers%2==0));
            int l=3*k+j;
            initial[l]+=w;
            if(t.small)continue;
            assert(t.powers<4);
            live[l]+=w;
            charged[l]+=w*t.contacts;
        }
    }
    Row check{},checkLate{};
    for(int i=2;i<nb;++i) {
        int p=bank[i];
        for(Z u=L/p+1;u<=U/p;++u) {
            if(!unit(u))continue;
            Z x=p*u;
            assert(pulse(p,x) && x<=U && L<x);
            auto &t=tags[x-L];
            if(p<=s) {
                if(t.small==255)continue;
                assert(t.small);
                t.small=255;
            } else if(t.small)continue;
            int k=chart(x),f=t.copies(k);
            assert(!f || root(k,p));
            for(int j=0;j<3;j++) {
                int w=f*(j==0?1:j==1?t.powers>1:2*(t.powers%2==0));
                int l=3*k+j;
                starts[i][l]+=w;
                self[i][l]+=w*w;
                (p<=s?check:checkLate)[l]+=w;
            }
        }
    }
    for(int l=0;l<9;l++) {
        assert(check[l]+live[l]==initial[l] && checkLate[l]==charged[l]);
    }
    std::printf("%d",n);
    for(const Row &r:{initial,live,charged}) for(int v:r) std::printf(" %d",v);
    for(int i=2;i<nb;++i) {
        std::printf(" %d",bank[i]);
        for(int v:starts[i])std::printf(" %d",v);
        for(int v:self[i])std::printf(" %d",v);
    }
    std::puts("");
}
int main() {
    auto bank=generate(2000000);
    for(int n=30;n<=3500;++n)scan(n,bank);
    for(int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000})scan(n,bank);
}
