// Exact signed Buchstab branches. Each shape chooses its own maximizing seed order.
#define main v17_reference_entry
#include "native_v17.cpp"
#undef main
#include <cassert>
#include <unordered_map>
#include <limits>
#include "wheel.hpp"
using Triple=std::array<i64,3>;
using Choices=std::array<unsigned char,3>;
struct Cell{Triple score{};Choices last{};};
struct SignedRow{Triple val{};std::array<unsigned,3> formula{};};
struct Wick{
    WheelFormula rotor; int n,q,w,K;std::vector<int> p;std::vector<SignedRow> lower,upper;
    std::vector<Triple> raw;
    std::unordered_map<uint64_t,Cell> memo;
    unsigned full;
    long long states=0;
    int top(unsigned mask) const{return mask?31-__builtin_clz(mask):-1;}
    Wick(int N,int W,int seed,int chain=0):rotor(W),n(N),q(chain?2*N*chain+chain*chain-1:2*N),w(W),K(seed),p(primes(chain?N+chain-1:N)),
        lower(q+1),upper(q+1),raw(q+1),full((1u<<K)-1){
        p.erase(std::remove_if(p.begin(),p.end(),[&](int a){return w%a==0;}),p.end());
        for(int d=1;d<=q;++d){
            // All prices are polynomial moments of supported arithmetic progressions.
            // Prime rows above the square cutoff are never used by a Wick branch.
            if(chain){
                Range shell{n,chain,i64(n)*n,i64(n)*n+q,q,q};
                auto exact=shell.price(d);for(int k=0;k<3;k++){assert(exact[k]>=0 && exact[k]<=std::numeric_limits<i64>::max());raw[d][k]=i64(exact[k]);}
                continue;
            }
            if(d>n && std::binary_search(p.begin(),p.end(),d))continue;
            if(d>n){bool prime=true;for(int k=2;k<=d/k;k++)if(d%k==0){prime=false;break;}if(prime)continue;}
            i64 lo=i64(n)*n, a=d-lo%d, count=(q-a)/d+1;
            i64 l=a>n?0:1+(n-a)/d;
            Z t1=Z(count)*a+Z(d)*count*(count-1)/2;
            Z t2=Z(count)*a*a+Z(a)*d*count*(count-1)
                    +Z(d)*d*count*(count-1)*(2*count-1)/6;
            Z s1=Z(l)*a+Z(d)*l*(l-1)/2;
            raw[d]={count,i64((2*s1+Z(count-l)*q-t1)*n),i64(q*t1-t2)};
        }
        for(int d=1;d<=q;d++)if(std::__gcd(d,w)==1){
            auto source=[&](int h){ assert(h<=q);return raw[h];};
            lower[d].val=rotor.price<i64>(d,q,1,source,&lower[d].formula);
            upper[d].val=rotor.price<i64>(d,q,-1,source,&upper[d].formula);
        }
    }
    uint64_t key(int d,unsigned mask,int sg) const{return (uint64_t(d)<<(K+1))|(mask<<1)|(sg>0);}
    bool forbidden(int d,unsigned mask,int large,int sign)const{
        if(sign<0)return false;
        if(large>K && i64(d)*p[large-1]>q)return true;
        return mask && i64(d)*p[top(mask)]>q;
    }
    Cell order(int d,unsigned mask,int sg){
        if(!mask)return {};
        if(sg<0){
            while(mask && i64(d)*p[top(mask)]>q)mask^=1u<<top(mask);
            if(!mask)return {};
        }
        uint64_t id=key(d,mask,sg);auto found=memo.find(id);
        if(found!=memo.end())return found->second;
        Cell best;best.score.fill(std::numeric_limits<i64>::min());
        for(unsigned bits=mask;bits;bits&=bits-1){
            int i=__builtin_ctz(bits);unsigned rem=mask^(1u<<i);
            const auto prior=order(d,rem,sg).score;
            const auto branch=score(d*p[i],rem,K,-sg);
            for(int k=0;k<3;k++){
                i64 v=prior[k]+(sg<0?std::max(i64(0),branch[k]):branch[k]);
                if(v>best.score[k]){best.score[k]=v;best.last[k]=i;}
            }
        }
        memo.emplace(id,best);++states;return best;
    }
    Triple score(int d,unsigned mask,int j,int sg){
        if(d>q || forbidden(d,mask,j,sg))return {};
        auto out=order(d,mask,sg).score;
        for(int k=0;k<3;k++)out[k]+=sg*(sg>0?lower[d].val[k]:upper[d].val[k]);
        for(int i=K;i<j;i++){
            i64 child=i64(d)*p[i];if(child>q)break;
            if(sg<0 && i>K && child*p[i-1]>q)break;
            auto v=score(child,mask,i,-sg);
            for(int k=0;k<3;k++)if(sg>0||v[k]>0)out[k]+=v[k];
        }
        return out;
    }
    void terms(int d,unsigned mask,int j,int sg,int k,std::vector<int>& out){
        if(d>q||forbidden(d,mask,j,sg))return;
        unsigned f=(sg>0?lower[d]:upper[d]).formula[k];
        for(int i=0;i<rotor.count;i++)if(f&(1u<<i))out.push_back(sg*rotor.sgn[i]*rotor.div[i]*d);
        auto branch=[&](int h,unsigned smaller,int before){
            if(h<=q && (sg>0||score(h,smaller,before,-sg)[k]>0))terms(h,smaller,before,-sg,k,out);
        };
        for(int i=K;i<j;i++){
            i64 child=i64(d)*p[i];if(child>q)break;
            if(sg<0 && i>K && child*p[i-1]>q)break;
            branch(child,mask,i);
        }
        while(mask){
            int i=top(mask);
            if(sg<0&&i64(d)*p[i]>q){mask^=1u<<i;continue;}
            i=order(d,mask,sg).last[k];mask^=1u<<i;
            branch(d*p[i],mask,K);
        }
    }
    void run(bool witness,bool fulltrace=false){
        Triple cumulative{};std::array<bool,3> failed{};
        for(int i=0;i<int(p.size());++i){
            memo.clear();
            bool reset=i<K;
            unsigned mask=reset?((1u<<(i+1))-1):full;
            int d=reset?1:p[i],before=reset?K:i,sign=reset?1:-1;
            auto branch=score(d,mask,before,sign);
            for(int k=0;k<3;++k){
                if(i==0&&!reset){branch[k]+=lower[1].val[k];}
                if(!reset && i>0)assert(branch[k]<=0);
                cumulative[k]=(reset?0:cumulative[k])+branch[k];
                std::cout<<p[i]<<" "<<k<<" "<<cumulative[k]<<" "<<(reset?'S':'D');
                if(witness){
                    std::vector<int> line;
                    if(i==0&&!reset)terms(1,0,0,1,k,line);
                    terms(d,mask,before,sign,k,line);
                    for(int t:line)std::cout<<" "<<t;
                }
                std::cout<<"\n";
                failed[k]=failed[k]||cumulative[k]<=0;
            }
            if(!fulltrace&&failed[0]&&failed[1]&&failed[2])break;
        }
        std::cout<<"states "<<states<<"\n";
    }
};
int main(int argc,char**argv){
    if(argc!=5&&argc!=6)return 2;
    int n=std::stoi(argv[1]),w=std::stoi(argv[2]),k=std::stoi(argv[3]);
    assert(n<=262144&&n>=1024&&(w==1||w==6||w==30)&&k>=0&&k<=11);
    int m=argc==6?std::stoi(argv[5]):0;if(m)assert(n==1024&&m<=9);Wick e(n,w,k,m);e.run(std::stoi(argv[4]),m>0);
}
