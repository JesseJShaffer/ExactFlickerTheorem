// Native M6 unit positions, frozen z, varying block endpoints.
// Directions are (source, cofactor) and (least cofactor owner, quotient).
#include "m6_grid.hpp"
#include <string>
#include <limits>

struct Counts {
    I wide=0, supported=0,near=0,cube=0,square=0;
    I sqKeep=0,both=0;
};
struct Read {
    I t=0,p=0,u=0,a=0,b=0;
};
int main(int argc,char* argv[]){
    assert(argc==5);
    int W=stoi(argv[1]),h=stoi(argv[2]),T=stoi(argv[3]),z=stoi(argv[4]);
    const I U=I(T+h)*W-1,V=U/(z+1);
    const Board6 g(W,z,U);
    assert(V<I(z+1)*(z+1) && z<std::numeric_limits<uint16_t>::max());
    const int n=int(g.heads.size());
    vector<I> sq,cube;
    for(I y:g.heads){sq.push_back((y+1)*(y+1));cube.push_back(sq.back()*(y+1));}
    vector<Counts> sum(n+1);
    vector<Read> example(n),repeat(n);
    // Rank of a #171 source below an address. Each index is a bank prefix.
    I limit=0;
    while((limit+1)*(limit+1)<=U)++limit;
    vector<int> pi(limit+1);
    for(I i=1;i<=limit;++i)
        pi[i]=pi[i-1]+int(pi[i-1]<int(g.bank.size()) && g.bank[pi[i-1]]==i);
    auto late=[&](I top){return max(0,pi[min(limit,top)]-pi[z]);};
    auto slot=[&](I i){return i/g.C*W+g.unit[i%g.C];};
    // Only W-unit cofactors can survive even the lowest recorded head.
    // A composite u <= V has a first proper source strictly below z+1.
    vector<uint16_t> first(g.position(V+1));
    for(I a:g.bank){
        if(a<g.q)continue;
        if(a*a>V)break;
        const I stop=g.position(V/a+1);
        for(I i=g.position(a);i<stop;++i){
            I u=a*slot(i);
            auto& k=first[g.position(u)];
            if(!k) k=a;
        }
    }
    int lo,hi,prior=0;
    I nblocks=0,active=0,wideCap=0,wp=0,np=0;
    while(cin>>lo>>hi){
        assert(prior<lo && lo<=hi && hi<=T); prior=hi;
        I root=0,tip=0;
        for(int t=lo;t<=hi;++t){
            const I top=I(t+h)*W-1;
            ++nblocks;
            while((root+1)*(root+1)<=top)++root;
            while(2*(tip+1)*(tip+1)<=top)++tip;
            active+=late(root);
            wideCap+=late(tip);
            for(int i=0;i<n;++i){
                sum[i].sqKeep+=late(min(root,top/sq[i]));
                sum[i].both+=late(min(tip,top/sq[i]));
            }
        }
        const I left=I(lo)*W,right=I(hi+h)*W-1;
        for(I p:g.bank){
            if(p<=z) continue;
            if(p*(p+2)>right)break;
            const I stop=g.position(right/p+1);
            for(I i=g.position(max(p+2,(left-1)/p+1));i<stop;++i){
                const I u=slot(i),x=p*u,w=x/W;
                const I l=max<I>(lo,w-h+1),r=min<I>(hi,w),mult=r-l+1;
                assert(l<=r && left<=x && x<=right && x%W && u>=p+2);
                const I a=first[i];
                if(!a){
                    if(u>=2*p) wp+=mult;
                    else np+=mult;
                    continue;
                }
                const int k=g.bucket[a];
                assert(k>0 && k<n && g.heads[k-1]<a && a<=g.heads[k]);
                if(u<2*p){
                    sum[0].near+=mult;sum[k].near-=mult;
                    assert(a*a<2*p); continue;
                }
                // All y with index < k accept this u. The strictest head
                // and the lowest top suffice for the entire rectangle.
                assert(sq[k-1]<=a*a && a*a<=u);
                if(p*max(2*p,sq[k-1])<=I(l+h)*W-1){
                    sum[0].supported+=mult;sum[k].supported-=mult;
                }
                sum[0].wide+=mult;sum[k].wide-=mult;
                if(cube[k-1]<=(I(l+h)*W-1)/p)continue;
                const I b=u/a;
                // Check both factors independently against the generated bank.
                assert(a<=b && a*b==u && b<=limit && pi[a]!=pi[a-1] && pi[b]!=pi[b-1]);
                assert((a==b?rsc(2):rsc(1)+rsc(1))==(a==b?65552:2));
                for(I t=l;t<=r;++t){
                    const I top=I(t+h)*W-1;
                    const int m=int(upper_bound(cube.begin(),cube.begin()+k,top/p)-cube.begin());
                    if(m==k)break;
                    assert(top<p*cube[m] && g.heads[k-1]<a);
                    ++sum[m].cube;--sum[k].cube;
                    if(a==b){++sum[m].square;--sum[k].square;}
                    auto& eg=a==b?repeat:example;
                    for(int j=m;j<k;++j)if(!eg[j].p)eg[j]={t,p,u,a,b};
                }
            }
        }
    }
    cout<<nblocks<<" "<<active<<" "<<wideCap<<" "<<wp<<" "<<np<<"\n";
    for(int i=0;i<n;++i){
        Counts& s=sum[i];
        if(i){
            s.supported+=sum[i-1].supported;
            s.wide+=sum[i-1].wide;s.near+=sum[i-1].near;
            s.cube+=sum[i-1].cube;s.square+=sum[i-1].square;
        }
        assert(0<=s.square && s.square<=s.cube && s.cube<=s.wide);
        cout<<g.heads[i]<<" "<<s.sqKeep<<" "<<s.both<<" "<<s.wide<<" "<<s.near
            <<" "<<s.cube<<" "<<s.square<<" "<<s.supported;
        for(auto a:{example[i],repeat[i]}) cout<<" "<<a.t<<" "<<a.p<<" "<<a.u<<" "<<a.a<<" "<<a.b;
        cout<<"\n";
    }
}
