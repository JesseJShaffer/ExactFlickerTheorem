#include "../CrescentGrid/pulse_bank.hpp"
// Invert by a here, independently of GammaCrossing's b sweep.
constexpr int H=2000000;
Z square(Z x) {return x*x;}
struct Read {
    int depth=0,legs=0,limit=0;
    bool full=true;
};
bool allow(int r,int p) {
    if(r==11) return (p%3==1)==(p%4==1);
    return r==7?p%3==1:p%4==1;
}
void inspect(int n, const vector<int>& least, const vector<int>& bank) {
    Z L=square(n),U=L+2*n;
    int s=1,z=1;
    for(;square(s+1)<=n;++s){}
    for(;square(z+1)*(z+1)<=U;++z){}
    vector<Read> T(2*n+1);
    {
        vector<Z> tail(2*n+1);
        for(int i=1;i<=2*n;++i) tail[i]=L+i;
        for(int p:bank) {
            if(p>n) break;
            for(Z u=L/p+1;u<=U/p;++u) {
                Z x=p*u;
                int i=int(x-L);
                T[i].full&=allow(x%12,p);
                for(int j=0;j<63 && pulse(p,tail[i]);++j) {
                    tail[i]/=p; ++T[i].depth;
                }
            }
        }
        for(int i=1;i<=2*n;++i) if(tail[i]>1) {
            assert(tail[i]>n && pulse(tail[i],L+i));
            T[i].full&=allow((L+i)%12,tail[i]%12);
            ++T[i].depth;
        }
    }
    for(int k:{1,3,-3}) {
        int lo=k>0?n:0,hi=lo;
        for(int a=1;a<=n;++a) {
            if(k>0) {
                for(;lo>0 && square(a)+k*square(lo)>L;--lo){}
                for(;hi>0 && square(a)+k*square(hi)>U;--hi){}
            } else {
                for(;lo<n && 3*square(lo+1)-square(a)<=L;++lo){}
                for(;hi<n && 3*square(hi+1)-square(a)<=U;++hi){}
            }
            for(int b=lo+1;b<=hi;++b) {
                if(k!=3 && a>=b) continue;
                Z x=k>0?square(a)+k*square(b):3*square(b)-square(a);
                assert(L<x && x<=U);
                int r=x%12;
                if(!(k==1?(r==1||r==5):(k==3?r==7:r==11))) continue;
                auto& t=T[x-L]; ++t.legs;
                int limit=n+1;
                for(int j=0,v=a;j<63 && v>1;++j) {
                    int p=least[v];
                    assert(p>1 && pulse(p,v));
                    if(pulse(p,b)) {limit=p;break;}
                    v/=p;
                }
                t.limit=std::max(t.limit,limit);
            }
        }
    }
    std::array<Z,17> sums{};
    for(int i=1;i<=2*n;++i) {
        Z x=L+i;
        int r=x%12;
        if(r!=1 && r!=5 && r!=7 && r!=11) continue;
        const auto& t=T[i];
        assert(t.full==(t.limit==n+1));
        bool F=t.full,R=t.legs>1,S=t.legs==1,P=t.depth==1;
        bool A=t.limit>s,B=t.limit>z;
        assert(t.depth>0 && P==(F&&S));
        if(A && !F) std::printf("e %lld %d %d %d %d\n",(long long)x,t.limit,S,B,t.depth);
        int wt=(t.depth%2==0)*2;
        Z costs[]={P,F,R,S,A,B,A&&R,B&&R,A&&S,B&&S,
                   (A&&S)*(1-P),(B&&S)*(1-P),(A&&S)*wt,(B&&S)*wt,wt*(F-(A&&R)),wt*(F-(B&&R)),t.legs};
        static_assert(sizeof(costs)==sizeof(sums));
        for(unsigned c=0;c<sums.size();++c) sums[c]+=costs[c];
    }
    std::printf("n %d %d %d",n,s,z);
    for(auto a:sums) std::printf(" %lld",(long long)a);
    std::puts("");
}
int main() {
    auto bank=generate(H);
    vector<int> least(H+1);
    for(int p:bank) for(int u=1;u<=H/p;++u) if(!least[u*p]) least[u*p]=p;
    for(int n=30;n<=3500;++n) inspect(n,least,bank);
    for(int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000})
        inspect(n,least,bank);
}
