// Every certified score in this file is a linear combination of supported
// progression moments. The support bank contains no classification of shell slots.
#define main old_native_reference
#include "native_v17.cpp"
#undef main
#include "wheel.hpp"
#include <unordered_map>
#include <limits>
using Triple=Row;
struct Cell{Triple score{};std::array<unsigned char,3> last{};};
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

struct SeedPlan {
    struct Step {int own_idx=0, offset=0, length=0, sign=0;};
    struct Pair {int left,right;};
    int K;bool wheel_one;
    std::vector<Step> steps{{}};
    std::vector<Pair> choices;
    std::vector<int> leaves; // sign encoded by plus or minus seed multiplier
    std::unordered_map<int,int> memo;
    std::vector<long long> mult;
    long long limit;
    int answer=0;
    SeedPlan(const std::vector<int>& source,long long y,int mask,int s,bool unit):K(9),wheel_one(unit),mult(1<<9,1),limit(y){
        for(int t=1;t<(1<<9);t++)mult[t]=mult[t&(t-1)]*source[__builtin_ctz(t)];
        answer=make(0,mask,s);
        memo.clear();memo.rehash(0);mult.clear();
    }
    int make(int used,int mask,int sign){
        while(mask && mult[used|(1<<(31-__builtin_clz(unsigned(mask))))]>limit){
            if(sign>0)return 0;
            mask^=1<<(31-__builtin_clz(unsigned(mask)));
        }
        int key=((used<<9)|mask)*2+(sign>0);
        auto old=memo.find(key);if(old!=memo.end())return old->second;
        Step step;step.sign=sign;
        if(!mask){step.own_idx=leaves.size();leaves.push_back(sign*int(mult[used]));}
        else {
            std::array<Pair,9> next;
            bool complete=wheel_one && mult[used|mask]<=limit;
            int alternatives=complete?(mask&-mask):mask;if(complete)step.sign=1;
            for(int t=alternatives;t;t&=t-1){int bit=t&-t,rem=mask^bit;
                int a=make(used,rem,sign),b=make(used|bit,rem,-sign);
                bool dup=false;for(int j=0;j<step.length;j++)if(next[j].left==a&&next[j].right==b)dup=true;
                if(!dup)next[step.length++]={a,b};
            }
            if(step.length==1 && next[0].right==0){memo[key]=next[0].left;return next[0].left;}
            step.offset=choices.size();for(int j=0;j<step.length;j++)choices.push_back(next[j]);
        }
        int id=steps.size();steps.push_back(step);memo[key]=id;return id;
    }
    template<class I,class Price> Row evaluate(int d,Price price){
        using Vec=std::array<I,3>;
        static std::vector<Vec> values;
        if(answer==0)return {};
        if(steps[answer].length==0)return price(d,steps[answer].sign);
        if(values.size()<steps.size())values.resize(steps.size());
        for(int i=1;i<(int)steps.size();i++){
            auto &t=steps[i];auto &v=values[i];
            if(t.length==0){
                int s=leaves[t.own_idx];auto a=price(d*std::abs(s),s<0?-1:1);
                for(int k=0;k<3;k++)v[k]=static_cast<I>(a[k]);
                continue;
            }
            // The first option initializes the max, eliminating synthetic infinities.
            int begin=t.offset,end=t.offset+t.length;
            if(t.sign>0){
                const auto &l=values[choices[begin].left],&r=values[choices[begin].right];
                for(int k=0;k<3;k++)v[k]=l[k]+r[k];
                for(int j=begin+1;j<end;j++){
                    const auto &a=values[choices[j].left],&b=values[choices[j].right];
                    for(int k=0;k<3;k++)v[k]=std::max(v[k],a[k]+b[k]);
                }
            }else{
                const auto &l=values[choices[begin].left],&r=values[choices[begin].right];
                for(int k=0;k<3;k++)v[k]=l[k]+std::max(I(0),r[k]);
                for(int j=begin+1;j<end;j++){
                    const auto &a=values[choices[j].left],&b=values[choices[j].right];
                    for(int k=0;k<3;k++)v[k]=std::max(v[k],a[k]+std::max(I(0),b[k]));
                }
            }
        }
        const auto &z=values[answer];return {z[0],z[1],z[2]};
    }
};

struct WideWick{
    Range shell;WheelFormula wheel;
    int n,m,q,K=9;unsigned full=(1<<9)-1;
    std::vector<int> p;
    std::unordered_map<uint64_t,Cell> memo;long long states=0;

    WideWick(int N,int M,int W):shell{N,M,i64(N)*N,i64(N+M)*(N+M)-1,2LL*N*M+i64(M)*M-1,2LL*N*M+i64(M)*M-1},wheel(W),n(N),m(M),q(shell.q),p(primes(N+M-1)){
        p.erase(std::remove_if(p.begin(),p.end(),[&](int a){return W%a==0;}),p.end());
    }
    int top(unsigned mask)const{return mask?31-__builtin_clz(mask):-1;}
    Row own(int d,int sg){
        auto raw=[&](int h){return units(quick(shell,h),n);};
        Row v=wheel.W==1?raw(d):wheel.price<Z>(d,q,sg,raw);
        if(sg<0)for(auto &x:v)x=-x;
        return v;
    }
    std::vector<long long> limits;
    inline static std::unordered_map<int,SeedPlan> plans;
    Triple score(int d,unsigned mask,int j,int sg){
        if(d>q || (sg>0 && ((j>K && i64(d)*p[j-1]>q)||(mask&&i64(d)*p[top(mask)]>q))))return {};
        if(limits.empty()){
            limits={1};for(int i=0;i<K;i++){unsigned l=limits.size();for(unsigned h=0;h<l;h++)limits.push_back(limits[h]*p[i]);}
            std::sort(limits.begin(),limits.end());
        }
        int y=q/d;
        auto last=std::upper_bound(limits.begin(),limits.end(),y)-1;
        int key=((last-limits.begin())*512+mask)*2+(sg>0);
        auto it=plans.try_emplace(key,p,*last,mask,sg,wheel.W==1).first;
        auto leaf=[&](int h,int sign){return own(h,sign);};
        // A reordered subtree contains each squarefree monomial at most once.
        // Sum of its absolute weights is at most (4096+5*H/d)*H^2/4:
        // the product over the first twelve primes of (1+1/p) is <5.
        // At most 2^(9+3) squarefree products occur, including all wheel terms.
        Z H=shell.span;
        bool fits=(4097+5*H/d)*H*H<Z(4)*std::numeric_limits<i64>::max();
        Row out=fits?it->second.evaluate<i64>(d,leaf):it->second.evaluate<Z>(d,leaf);
        for(int i=K;i<j;i++){
            i64 child=i64(d)*p[i];if(child>q)break;
            if(sg<0 && i>K && child*p[i-1]>q)break;
            auto v=score(child,mask,i,-sg);
            for(int k=0;k<3;k++)if(sg>0||v[k]>0)out[k]+=v[k];
        }
        return out;
    }
    // p owns the smaller prime of a surviving semiprime. All quotient sieving
    // primes below are <p. Clipping at p^2 also prevents double counting.
    Row quotient(int p0,int e)const{
        int d=p0*e;assert(d<=q);
        if(p0<=n)return units(quick(shell,d),n);
        i64 lo=i64(p0)*p0-1,start=shell.lo,hi=shell.hi,H=shell.span;
        i64 ia=lo/d+1,ib=hi/d;if(ia>ib)return {};
        Z t=Z(d)*ia-start,c=ib-ia+1;
        Z linear=c*t+d*c*(c-1)/2,square=c*t*t+t*d*c*(c-1)+Z(d)*d*c*(c-1)*(2*c-1)/6;
        i64 cnt=std::max(0LL,std::min(ib,(start+H/2)/d)-ia+1);
        Z left=cnt*t+Z(d)*cnt*(cnt-1)/2;
        Row out={c,(2*left+(c-cnt)*H-linear)*n,H*linear-square};
        for(i64 k=((p0+d-1)/d)*i64(d);k<n+m;k+=d){Z u=Z(k)*k-start;out[0]--;out[1]-=n*std::min(u,Z(H)-u);out[2]-=u*(H-u);}
        return out;
    }
    Row caps(int p0,Row buch,std::array<int,3>& winner){
        int budget=q/p0;
        const int small[]={2,3,5,7,11,13,17,19};
        std::array<Row,256> moments;
        std::array<int,256> products;products[0]=1;
        auto raw=[&](int mask)->Row{
            return moments[mask];
        };
        // Cached physical-coordinate sums for allowed squarefree products
        // of at most eight quotient primes, without reading any quotient label.
        for(int mask=0;mask<256;mask++){
            if(mask){int i=__builtin_ctz(mask);products[mask]=products[mask&(mask-1)]*small[i];}
            if(products[mask]<=budget)moments[mask]=quotient(p0,products[mask]);
        }
        Row best=buch;winner.fill(0);
        auto update=[&](Row val,int denom,int id){
            for(int k=0;k<3;k++){
                int lattice=k==1?n:1;assert(val[k]>=0);
                Z rounded=(val[k]/(denom*lattice))*lattice;
                if(rounded<best[k]){best[k]=rounded;winner[k]=id;}
            }
        };
        for(int count=0;count<=5;count++){
            int wheelmask=(1<<count)-1;if(products[wheelmask]>budget)break;
            // Wheel-coprime Gram moments t0,t1,t2 equal weighted 1,r,r^2.
            auto conditioned=[&](int tail) {
                Row result{};
                for(int sub=wheelmask;;sub=(sub-1)&wheelmask){
                    assert(products[sub|tail]<=budget);
                    for(int k=0;k<3;k++)result[k]+=(__builtin_popcount(unsigned(sub))%2?-1:1)*raw(tail|sub)[k];
                    if(!sub)break;
                }return result;
            };
            Row C=conditioned(0);update(C,1,1);
            Row A{},pairs{};
            for(int i=count;i<8;i++){
                if(products[wheelmask]*small[i]>budget || small[i]>=p0)break;
                Row atom=conditioned(1<<i);
                Row one=C;for(int k=0;k<3;k++)one[k]-=atom[k];update(one,1,2);
                if(i>count && products[wheelmask]*small[i]*small[i-1]>budget)break;
                for(int k=0;k<3;k++)A[k]+=atom[k];
                for(int j=count;j<i;j++){
                    Row pair=conditioned((1<<i)|(1<<j));for(int k=0;k<3;k++)pairs[k]+=pair[k];
                }
                // G2=(3-2r+binom(r,2))/3 on nonnegative integer ranks.
                Row g;for(int k=0;k<3;k++)g[k]=3*C[k]-2*A[k]+pairs[k];update(g,3,3);
                // Four rational Selberg squares, with lambda_1=1, always
                // score one on prime quotients and nonnegative elsewhere.
                for(auto ab:std::array<std::pair<int,int>,4>{{{1,1},{1,2},{2,3},{1,3}}}){
                    auto [a,b]=ab;Row s;for(int k=0;k<3;k++)s[k]=b*b*C[k]-2*a*b*A[k]+a*a*(A[k]+2*pairs[k]);
                    update(s,b*b,4);
                }
            }
        }
        return best;
    }
    void run(bool detail){
        struct Tip {int z;Row lower,cap,buch;std::array<int,3> source;};
        std::vector<Tip> tips;Row cumulative{};int cube_floor=0;
        while(i64(cube_floor+1)*(cube_floor+1)*(cube_floor+1)<=shell.hi)cube_floor++;
        for(int i=0;i<(int)p.size();i++){
            Row debit{};
            if(i<K)cumulative=score(1,(1u<<(i+1))-1,K,1);
            else{
                auto b=score(p[i],full,i,-1);for(int k=0;k<3;k++){assert(b[k]<=0);debit[k]=-b[k];cumulative[k]+=b[k];}
            }
            int z=i+1==(int)p.size()?n+m-1:p[i+1]-1;
            if(z>cube_floor){
                Tip t{z,cumulative,{},{},{}};
                if(!tips.empty()){t.buch=debit;t.cap=caps(p[i],debit,t.source);}
                tips.push_back(t);
            }
        }
        assert(!tips.empty());
        Row upper{},at{},umax{},lmax{};std::array<int,3> zbest{},zfirst{},counts{};
        std::array<std::array<int,5>,3> sourceCounts{};
        for(int i=tips.size()-1;i>=0;i--){
            auto &t=tips[i];
            for(int k=0;k<3;k++){
                if(t.lower[k]>upper[k]){zfirst[k]=t.z;counts[k]++;}
                if(i+1<(int)tips.size() && upper[k]>0 && t.lower[k]>0){
                    // Compare exact positive ratios by continued fractions to
                    // avoid overflow from multiplying two 128-bit samples.
                    auto greater=[](Z a,Z b,Z c,Z d){
                        int s=1;
                        while(true){Z x=a/b,y=c/d;if(x!=y)return s>0?x>y:x<y;
                            a%=b;c%=d;if(!a||!c)return s>0?a>c:a<c;
                            std::swap(a,b);std::swap(c,d);s=-s;}
                    };
                    if(!zbest[k]||greater(t.lower[k],upper[k],lmax[k],umax[k])){zbest[k]=t.z;lmax[k]=t.lower[k];umax[k]=upper[k];}
                }
                if(i)sourceCounts[k][t.source[k]]++;
                upper[k]+=t.cap[k];
            }
        }
        if(detail){
            for(int i=0;i<(int)tips.size();i++){
                const auto &t=tips[i];
                std::cout<<"tip "<<t.z;for(int k=0;k<3;k++)std::cout<<" "<<str(t.lower[k])<<" "<<str(t.buch[k])<<" "<<str(t.cap[k])<<" "<<t.source[k];
                std::cout<<"\n";
            }
        }
        auto& first=tips.front();auto& last=tips.back();
        std::cout<<m<<" "<<first.z<<" "<<last.z<<" "<<tips.size();
        for(int k=0;k<3;k++){
            std::cout<<" "<<str(first.lower[k])<<" "<<str(upper[k])<<" "<<str(last.lower[k])<<" "<<zbest[k]<<" "<<str(lmax[k])<<" "<<str(umax[k])<<" "<<zfirst[k]<<" "<<counts[k];
            for(int c:sourceCounts[k])std::cout<<" "<<c;
            // Since cap_p <= the next nonnegative K9 debit, L(z)-U(z)
            // is nonincreasing on this exact list, including its last point.
            assert((counts[k]>0)==(first.lower[k]>upper[k]));
        }std::cout<<std::endl;
    }

};
int main(int argc,char**argv){
    assert(argc==5||argc==6);int n=std::stoi(argv[1]),w=std::stoi(argv[2]);
    for(int m=std::stoi(argv[3]);m<=std::stoi(argv[4]);m++){WideWick e(n,m,w);e.run(argc==6);}
}
