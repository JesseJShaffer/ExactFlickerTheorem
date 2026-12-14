// Pure-prime chain receiver (ascending tree, v18 convention), including all seams.
#define main historical_reference_main
#include "native_v17.cpp"
#undef main
#include "wheel.hpp"
#include <numeric>
// All weighted moments have a closed integer progression sum. H is below 260M
// on this grid; the bracket multiplying c fits int64, while their product
// is explicitly widened. Scale quadratic scores by six internally.
inline Row quick(const Range& s,int d){
    assert(s.span<260000000 && d>0 && d<=s.q);
    i64 H=s.span,a=d-s.lo%d;
    if(a>H)return {};
    i64 c=1+(H-a)/d,t=(c-1)*d;
    i64 l=(a>H/2?0:1+(H/2-a)/d);
    i64 first=c*(2*a+t)/2;
    Row out={c, l*(2*a+(l-1)*d)+(c-l)*H-first,
        Z(c)*(6*a*(H-a)+3*t*(H-2*a)-t*(2*t+d))};
    if(d<s.n+s.m){
        // This entire branch uses squarefree d, so d|k^2 iff d|k.
        for(i64 k=(s.n/d+1)*d;k<s.n+s.m;k+=d){
            i64 u=k*k-s.lo;out[0]--;out[1]-=std::min(u,H-u);out[2]-=Z(6)*u*(H-u);
        }
    }
    return out;
}
inline Row units(Row v,i64 n){v[1]*=n;assert(v[2]%6==0);v[2]/=6;return v;}
struct Chain {
    Range shell;const std::vector<int>& head; const WheelFormula& wheel;
    Row value(int d,int sign)const {
        auto body=[&](int t){assert(t<=shell.q);return quick(shell,t);};
        if(wheel.W==1)return body(d);
        return wheel.price<Z>(d,shell.q,sign,body);
    }
    Row branch(int d,int j,int sign)const {
        Row out=value(d,sign);if(sign<0)for(auto &v:out)v=-v;
        for(int i=0;i<j;++i){i64 h=i64(d)*head[i];if(h>shell.q)break;
            if(sign<0&&i&&h*head[i-1]>shell.q)break;
            auto child=branch(h,i,-sign);
            for(int k=0;k<3;k++)if(sign>0||child[k]>0)out[k]+=child[k];
        }return out;
    }
};
// Every admissible tree is pointwise at most the rough indicator. In a
// block of increasing M, the weights grow pointwise and the trees through
// the smallest head embed in the family with the largest support budget.
struct Search {
    int n;const std::vector<int>& primes;const WheelFormula &wheel;
    std::array<int,3> first{};bool verify_blocks=false;
    Range shape(int m) const {i64 q=2LL*n*m+i64(m)*m,H=q-1,start=i64(n)*n;return {n,m,start,start+H,H,q};}
    Row residue_upper(const Range& s,int budget,int limit)const {
        std::vector<std::pair<int,int>> terms={{1,1}};int period=1;
        for(int p=2;p<=limit;p++){
            bool prime=true;for(int i=2;i<=p/i;i++)if(p%i==0){prime=false;break;}
            if(!prime)continue;
            if(period>budget/p)break;period*=p;
            int len=terms.size();for(int i=0;i<len;i++)terms.emplace_back(terms[i].first*p,-terms[i].second);
        }
        Row v{};for(auto [d,sign]:terms){assert(d<=budget);auto t=quick(s,d);for(int k=0;k<3;k++)v[k]+=sign*t[k];}
        return v;
    }
    void locate(int a,int b){
        if(first[0]&&first[1]&&first[2])return;
        auto sa=shape(a),sb=shape(b);Row delta{};
        if(a<b){
            auto low=residue_upper(sa,sa.q,n+a-1),high=residue_upper(sb,sa.q,n+a-1);
            for(int i=0;i<3;i++){delta[i]=high[i]-low[i];assert(delta[i]>=0);}
        }
        sa.q=sb.q;Chain c{sa,primes,wheel};
        Row v=c.value(1,1);bool possible=true;int tip=0;
        for(int i=0;i<(int)primes.size()&&primes[i]<n+a;i++){
            auto t=c.branch(primes[i],i,-1);possible=false;tip=primes[i];
            for(int k=0;k<3;k++){assert(t[k]<=0);v[k]+=t[k];if(!first[k]&&v[k]+delta[k]>0)possible=true;}
            if(!possible)break;
        }
        if(!possible || a==b){
            v=units(v,n);delta=units(delta,n);
            std::cout<<"B "<<a<<" "<<b<<" "<<tip;for(int k=0;k<3;k++)std::cout<<" "<<str(v[k])<<" "<<str(delta[k]);std::cout<<"\n";
            if(possible)for(int k=0;k<3;k++)if(!first[k]&&v[k]>0)first[k]=a;
            return;
        }
        assert(!verify_blocks);int mid=(a+b)/2;locate(a,mid);locate(mid+1,b);
    }
};
int main(int argc,char**argv) {
    assert(argc==6);int n=std::stoi(argv[1]),w=std::stoi(argv[2]),lo=std::stoi(argv[3]),hi=std::stoi(argv[4]);int mode=std::stoi(argv[5]);bool full=mode==1;
    auto ps=primes(n+hi);ps.erase(std::remove_if(ps.begin(),ps.end(),[&](int p){return w%p==0;}),ps.end());
    WheelFormula wheel(w);
    if(mode==2||mode==3){Search s{n,ps,wheel};
        if(mode==2){for(int a=lo;a<=hi;a*=2)s.locate(a,std::min(hi,2*a-1));}
        else{
            int a,b,next=lo;
            while(std::cin>>a>>b){assert(a==next && lo<=a && a<=b && b<=hi);next=b+1;if(!s.first[0]||!s.first[1]||!s.first[2])s.locate(a,b);}
            assert(s.first[0]&&s.first[1]&&s.first[2] && next-1>=*std::max_element(s.first.begin(),s.first.end()));
        }
        std::cout<<"F";for(int f:s.first)std::cout<<" "<<f;std::cout<<std::endl;return 0;}
    for(int m=lo;m<=hi;m++){i64 Q=2LL*n*m+i64(m)*m,H=Q-1,start=i64(n)*n;
        Chain c{{n,m,start,start+H,H,Q},ps,wheel};Row v=c.value(1,1);int last=0;
        for(int i=0;i<(int)ps.size()&&ps[i]<n+m;i++){
            auto b=c.branch(ps[i],i,-1);
            for(int k=0;k<3;k++){assert(b[k]<=0);v[k]+=b[k];}
            last=ps[i];if(!full&&std::max({v[0],v[1],v[2]})<=0)break;
        }
        v=units(v,n);std::cout<<m<<" "<<last;for(auto s:v)std::cout<<" "<<str(s);std::cout<<std::endl;
    }
}
