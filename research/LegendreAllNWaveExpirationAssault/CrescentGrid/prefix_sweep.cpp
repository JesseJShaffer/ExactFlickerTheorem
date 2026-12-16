#include "pulse_bank.hpp"
struct Support { int len=0; std::array<int,5> f{}; };
constexpr int labels=6;
void shell(int n, const vector<int>& primes, const vector<int>& lower) {
    Z L=Z(n)*n, U=L+2*n;
    int b=1,z=1;
    for (; Z(b+1)*(b+1)*(b+1)<=n; b++) {}
    for (; Z(z+1)*(z+1)*(z+1)<=U; z++) {}
    int c=b;
    // c is least with U < (z+1)(c+1)^3.
    for (; Z(c+1)*(c+1)*(c+1)<=U/(z+1); c++) {}
    vector<Support> supp(2*n);
    for (int p:primes) {
        if (p>n) break;
        for (Z a=L/p+1; a<=U/p; ++a) {
            auto& s=supp[a*p-L-1];
            if (p<=b) s.len=-1;
            else if (s.len>=0) { assert(s.len<5); s.f[s.len++]=p; }
        }
    }
    int supply=0, prime=0, del=0, even=0, projected=0, physical=0;
    vector<int> depth(2*n);
    for (int i=0;i<2*n;++i) {
        auto& s=supp[i];
        if (s.len<0) continue;
        physical++;
        Z x=L+i+1, v=x;
        for (int j=0;j<s.len;++j) {
            int p=s.f[j];
            assert(pulse(p,v));
            for(int k=0;k<5 && pulse(p,v);k++) { v/=p; depth[i]++; }
        }
        if(v>1){ assert(v>n); depth[i]++; }
        assert(depth[i]>=1 && depth[i]<=5 && (s.len==0)==(depth[i]==1));
        if (!s.len || s.f[0]>z) {
            supply++; prime+=s.len==0; del+=s.len!=0; even+=depth[i]%2==0;
        }
    }
    std::array<vector<int>,labels> refund;
    for(auto& r:refund) r.resize(z+2);
    // Signed increments indexed by physical slot. The label generation above z
    // is for independent validation and control membership only.
    vector<int> uncorrected(2*n), signal(2*n), occupied(2*n), credit(2*n);
    int gross=0, radial=0, radialEven=0, radialDel=0;
    vector<int> winner(2*n);
    for (int d=z+1; d<=n; ++d) {
        int p=lower[d];
        if (p<=b) continue;
        bool split=p<d;
        int q=d/p;
        for(Z u=L/d+1;u<=U/d;++u) {
            int i=int(u*d-L-1);
            const auto& s=supp[i];
            if (s.len<0) continue;
            int kd=0,ku=0,twice=0;
            for(int j=0;j<s.len && s.f[j]<=z;++j) {
                int a=s.f[j];
                Z v=d;
                for(int m=0;m<2 && pulse(a,v);++m,v/=a) kd++;
                v=u;
                for(int m=0;m<3 && pulse(a,v);++m,v/=a) {
                    ku++;
                    if(u/a<=z) twice++;
                }
            }
            assert(kd==2*split && ku<=3 && twice==2*(ku==2));
            auto raw=(1-kd)*(1-ku);
            int cell=raw-kd*(twice/2);
            uncorrected[i]+=raw;
            signal[i]+=cell;
            credit[i]+=kd*(twice/2);
            occupied[i]+=split;
            if(Z(p)*p==d) continue;
            gross++;
            assert(pulse(d,L+i+1) && depth[i]>=2);
            int root=z+1, orient=z+1, pair=z+1;
            Z D=1;
            for(int j=0;j<s.len && s.f[j]<=z;++j) {
                int a=s.f[j];
                if (!pulse(a,u)) continue;
                root=std::min(root,a);
                if (split && a<q && a!=p) pair=std::min(pair,a);
                Z t=u;
                for(int k=0;k<5 && pulse(a,t);k++) { D*=a; t/=a; }
                if (D>u/d) orient=std::min(orient,a);
            }
            int read=split?pair:orient;
            int stage[labels]={read,root,split?z+1:orient,split?pair:z+1,
                               Z(root)*d>u ? root:z+1, std::min(root,p)};
            for (int j=0;j<labels;++j) refund[j][stage[j]]++;
            if (read>z) {
                assert(!winner[i]); winner[i]=d; projected++;
            }
            if (Z(root)*root>d) {
                radial++; radialDel++; radialEven+=depth[i]%2==0;
            }
        }
    }
    long long main=0,grid=0,plain=0,fourth=0;
    int l3=0,l4=0,l5=0,deleted=0,evenRaw=0,bonus=0,positive=0,negative=0;
    for(int i=0;i<2*n;++i) {
        const auto& s=supp[i];
        if(s.len<0) continue;
        int k=0;
        for(int j=0;j<s.len && s.f[j]<=z;++j) {
            Z x=L+i+1;
            for(int m=0;m<5 && pulse(s.f[j],x);++m,x/=s.f[j])k++;
        }
        int J=occupied[i];
        int score=1-k-signal[i];
        int delta3=2*(k==3 && depth[i]==3);
        int delta4=(k==4 ? 3-J : 0);
        int delta5=(k==5 ? 4+2*J : 0);
        assert(credit[i]==2*J*(k==4));
        assert(delta4>=0 && score+delta3+delta4+delta5==int(depth[i]==1));
        assert(k!=5 || J<=10);
        if(depth[i]>1) deleted+=score;
        if(depth[i]%2==0) evenRaw+=score;
        main+=1-k;
        grid+=signal[i];
        positive+=std::max(0,signal[i]);
        negative+=std::max(0,-signal[i]);
        plain+=1-k-uncorrected[i];
        fourth+=credit[i];
        bonus+=(k==5 ? 12*J : 0);
        l3+=delta3; l4+=delta4; l5+=delta5;
    }
    assert(main-grid==plain+fourth && main-grid+l3+l4+l5==prime);
    assert(deleted<=0 && evenRaw<=0 && bonus<=5*l5);
    int first=0;
    for(int i=0;i<2*n;i++) {
        const auto& s=supp[i];
        if(s.len<=0) continue;
        Z x=L+i+1;
        if(s.f[0]>z) { assert(winner[i]==s.f[0]); continue; }
        if (s.len>=2 && Z(s.f[0])*s.f[1]<=n) {
            assert(winner[i]==s.f[0]*s.f[1]); first++;
        } else if(s.len>=2 && s.f[1]>z && x/s.f[0]/s.f[1]<=n && !pulse(s.f[0],x/s.f[0])) {
            assert(winner[i]==s.f[1]); first++;
        } else assert(!winner[i]);
    }
    assert(del+first==projected && del==even && radialDel>=del && radialEven>=even);
    std::printf("%d %d %d %d %d %d %d %d %d %d %d %d",n,b,z,c,physical,supply,prime,gross,projected,radial,del-radialDel,even-radialEven);
    for(auto& r:refund) {
        std::partial_sum(r.begin(),r.end(),r.begin());
        auto test=[&](int k){return supply-gross+r[std::min(z,k)];};
        int cut=int(std::upper_bound(r.begin()+b,r.end(),gross-supply)-r.begin());
        assert(test(z)<=prime);
        std::printf(" %d %d %d %d %d",cut,test(2*b),test(c),test(z),test(b));
    }
    std::printf(" %lld %lld %lld %lld %d %d %d %d %d %d %d %d\n",
                main,grid,plain,fourth,l3,l4,l5,deleted,evenRaw,bonus,positive,negative);
}
int main() {
    constexpr int limit=20000;
    constexpr int maxn=2000000;
    auto P=generate(maxn);
    vector<int> head(maxn+1);
    for(int p:P)
        for (int j=p;j<=maxn;j+=p) if (!head[j]) head[j]=p;
    for(int n=30;n<=limit;n++) shell(n,P,head);
    for(int n:{30030,50000,100003,250007,510510,1000000,2000000}) shell(n,P,head);
}
