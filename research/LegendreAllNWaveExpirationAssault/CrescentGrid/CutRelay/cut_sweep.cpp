// Independent column and address traversals. Only integer quotient pulses.
#include "../pulse_bank.hpp"
#include <set>
struct Label {
    std::array<int,8> primes{};
    int count=0, top=1;
    void add(int p,int d){assert(count<8); primes[count++]=p;top=std::max(top,d);}
};
Z power(Z v,int k,Z U){
    Z t=1;
    for(int i=0;i<k;++i){if(t>U/v)return U+1;t*=v;}
    return t;
}
int root(int k,Z U){
    int r=1;
    for(;power(r+1,k,U)<=U;++r){}
    return r;
}
struct Mark {
    unsigned low=~0U, flat=~0U;
    std::array<unsigned char,24> count{}, early{};
};
void measure(int n, const vector<int>& bank) {
    const Z L=Z(n)*n,U=L+2*n;
    int z=root(3,U), k=0;
    for(; (1LL<<(k+2))<=n; ++k){}
    std::set<Z> tips;
    for(int j=3;j<=55;j+=2){
        int a=root(j,U);
        if(a==1)break;
        if(power(a,j,U)>L)tips.insert(power(a,j,U));
    }
    vector<int> screens={2};
    if(n>=210)for(int e:{5,6,7,9,12,16,19})
        screens.push_back(std::max(2,root(e,U)));
    std::sort(screens.begin(),screens.end());
    screens.erase(std::unique(screens.begin(),screens.end()),screens.end());
    int R=n/k+1, s=root(2,n);
    vector<int> cuts={z,n-R,n-s,n-n/(k+2)};
    for(int b:screens){
        cuts.push_back(std::max(z,n/(b+1)));
        cuts.push_back(std::max(z,root(2,U/(b+1))));
    }
    std::sort(cuts.begin(),cuts.end());
    cuts.erase(std::unique(cuts.begin(),cuts.end()),cuts.end());
    int cols=int(cuts.size());
    assert(cols<=24 && cuts.back()<=n);
    auto mask=[&](int d){
        int j=std::lower_bound(cuts.begin(),cuts.end(),d)-cuts.begin();
        return ~0U<<j;
    };
    vector<Mark> rows(n);
    // First odd slot of (L,U] is L+1 for even n and L+2 for odd n.
    vector<int> bases(cols);
    {
        vector<Label> labels(n+1);
        vector<int> left(n+1);
        std::iota(left.begin(),left.end(),0);
        for(int p:bank){
            if(p>s)break;
            if(p==2)continue;
            for(int q=1;q<=n/p;q+=2){
                int d=p*q;
                Z a=p;
                for(int j=0;j<25 && pulse(a*p,d);++j)a*=p;
                labels[d].add(p,int(a));left[d]/=int(a);
            }
        }
        for(int d=3;d<=n;d+=2){
            auto& l=labels[d];
            if(left[d]>1){assert(left[d]>s);l.add(left[d],left[d]);}
            unsigned lo=mask(l.top), fl=mask(d);
            int up=l.count==1?int(std::lower_bound(cuts.begin(),cuts.end(),d)-cuts.begin()):0;
            for(int j=0;j<up;++j)++bases[j];
            for(Z u=L/d+1;u<=U/d;++u){
                if(pulse(2,u))continue;
                bool ok=true;
                for(int t=0;t<l.count;++t)if(pulse(l.primes[t],u)){ok=false;break;}
                if(!ok)continue;
                Z x=d*u;
                Mark& m=rows[(x-L-1)/2];
                m.low^=lo;m.flat^=fl;
                for(int j=0;j<up;++j)++m.count[j];
                if(up && x+2*d<=U) {
                    Z t=(u+d)/2-n,y=(u-d)/2;
                    assert(t>=1 && x+y*y==(n+t)*(n+t));
                    assert(y*y<t*(2*n+t) && t*(2*n+t)<(y+1)*(y+1));
                    assert(2*d*t<Z(n-d+1)*(n-d+1));
                    for(int t0=0;t0<up;++t0)++m.early[t0];
                }
            }
        }
    }
    // Independent #171 reference via every prime source through n.
    vector<int> first(n,n+1),rank(n);
    vector<Z> rem(n);
    for(int i=0;i<n;++i)rem[i]=L+2*i+1+(n&1);
    for(int p:bank){
        if(p>n)break;
        if(p==2)continue;
        for(Z u=L/p+1;u<=U/p;++u){
            if(pulse(2,u))continue;
            int i=int((p*u-L-1)/2);
            first[i]=std::min(first[i],p);
            ++rank[i];
            for(int j=0;j<55 && pulse(p,rem[i]);++j)rem[i]/=p;
            assert(!pulse(p,rem[i]));
        }
    }
    for(int i=0;i<n;++i){
        rank[i]+=rem[i]>1;
        if(tips.count(L+2*i+1+(n&1))){assert(first[i]<=n);first[i]=1;}
        if(first[i]>1)assert((first[i]>n)==(rank[i]==1));
    }
    for(int b:screens){
        for(int j=0;j<cols;++j){
            int c=cuts[j],A=0,P=0,K=0,G=0,D=0,mix=0,flat=0,deleted=0,paired=0,early=0;
            int run=0, prefix=0, lag=0, off=0, win=0;
            vector<int> buf(k);
            for(int i=0;i<n;++i){
                int g=rows[i].count[j];
                int bit=(rows[i].low>>j)&1U;
                int bySize=(rows[i].flat>>j)&1U;
                if(first[i]<=b)bit=0;
                else{
                    bool prime=first[i]>n;
                    assert(g<=2 && bit>=prime && bit<=prime+g && (g!=2||!bit));
                    if(c>=n/(b+1))assert(bit==prime+g%2);
                    if(U<Z(c+1)*(c+1)*(b+1))assert(bit==prime+g);
                    A++;P+=prime;K+=bit;G+=g;D+=g==2;mix+=g==1&&!bit;
                    flat+=bySize!=bit;off+=bySize;
                    early+=rows[i].early[j];
                    deleted+=prime?0:bit-g;
                    paired+=(rank[i]%2)?0:2*(bit-g);
                }
                prefix^=bit;
                if(i>=k-1)lag+=prefix^buf[i%k];
                buf[i%k]=prefix;
                run^=bit;
                if((i+1)%k==0||i+1==n){win+=run;run=0;}
            }
            assert(K-G+2*D+mix==P && deleted<=0 && paired<=0 && lag<=k*K && win<=K);
            std::printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
               n,b,c,A,P,K,G,D,mix,flat,off,deleted,paired,early,bases[j],lag,win);
        }
    }
}
int main(){
    auto bank=generate(2000000);
    for(int n=30;n<=3500;++n)measure(n,bank);
    for(int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000})measure(n,bank);
}
