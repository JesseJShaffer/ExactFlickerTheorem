#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using i64=long long;
using Z=__int128_t;
using Row=std::array<Z,3>;
std::string str(Z n){
    if(n<0)return "-"+str(-n);
    if(n<10)return std::string(1,'0'+int(n));
    return str(n/10)+char('0'+int(n%10));
}
std::vector<int> primes(int cap){
    std::vector<bool> composite(cap+1);std::vector<int> ps;
    for(int j=2;j<=cap;j++)if(!composite[j]){
        ps.push_back(j);
        if(i64(j)*j<=cap)for(int t=j*j;t<=cap;t+=j)composite[t]=true;
    }
    return ps;
}
struct Range{
    i64 n,m,lo,hi,span,q;
    // Sum of i^k for i=1,...,x; k up to 4.
    static Z power(Z x,int k){
        if(k==0)return x;
        if(k==1)return x*(x+1)/2;
        if(k==2)return x*(x+1)*(2*x+1)/6;
        if(k==3){Z v=x*(x+1)/2;return v*v;}
        return x*(x+1)*(2*x+1)*(3*x*x+3*x-1)/30;
    }
    Row price(int d)const{
        i64 a=lo/d+1,b=hi/d,c=b-a+1;
        if(c<=0)return {};
        Z t=i64(a)*d-lo;
        Z s1=c*t+Z(d)*power(c-1,1);
        Z s2=c*t*t+2*t*d*power(c-1,1)+Z(d)*d*power(c-1,2);
        i64 c1=std::max(0LL,std::min(b,(lo+span/2)/d)-a+1);
        Z left=c1*t+Z(d)*power(c1-1,1);
        Row h={c,(2*left+Z(c-c1)*span-s1)*n,span*s1-s2};
        // d is squarefree. Internal square k² contributes iff d|k.
        i64 ka=n/d+1,kb=(n+m-1)/d;
        if(kb<ka)return h;
        auto moments=[&](i64 end){
            if(end<ka)return Row{};
            Z j=end-ka+1,j2=power(end,2)-power(ka-1,2);
            Z v=Z(d)*d*j2, v2=Z(d)*d*d*d*(power(end,4)-power(ka-1,4));
            return Row{j,v-j*lo,v2-2*lo*v+j*lo*lo};
        };
        Row seams=moments(kb);
        i64 l=ka-1,r=kb+1;
        while(r>l+1){
            i64 mid=(l+r)/2;
            if(Z(mid)*d*mid*d<=lo+span/2)l=mid;else r=mid;
        }
        Row half=moments(l);
        h[0]-=seams[0];
        h[1]-=(2*half[1]+(seams[0]-half[0])*span-seams[1])*n;
        h[2]-=span*seams[1]-seams[2];
        return h;
    }
};
constexpr Z scale=Z(1)<<70;
Z down(Z x,int d){return x>=0?x/d:-((-x+d-1)/d);}
struct Value{
    Row s{},lower{},upper{};
    void plus(const Value& b){
        for(int k=0;k<3;k++){s[k]+=b.s[k];lower[k]+=b.lower[k];upper[k]+=b.upper[k];}
    }
    void positive(){
        for(int k=0;k<3;k++){s[k]=std::max(Z(0),s[k]);lower[k]=std::max(Z(0),lower[k]);upper[k]=std::max(Z(0),upper[k]);}
    }
};
struct Engine{
    Range wnd;std::vector<int> ps;int wheel;bool centered;
    long long queries=0,nodes=0,max_support=0;
    Row mass;
    std::vector<std::pair<int,int>> wheelTerms={{1,1}};
    Row counts(int d){
        if(d>wnd.q)throw std::logic_error("level");
        ++queries;max_support=std::max(i64(d),max_support);
        return wnd.price(d);
    }
    // Choose the best complete Bonferroni truncation, over all subsets of
    // the wheel primes, plus the valid partial lower debits for the others.
    Row weighted(int d,int sign){
        if(wheel==1)return counts(d);
        int maskCount=wheelTerms.size(), full=maskCount-1;
        std::vector<Row> hits(maskCount);
        for(int m=0;m<maskCount;m++)if(i64(d)*wheelTerms[m].first<=wnd.q)
            hits[m]=counts(d*wheelTerms[m].first);
        Row best=sign>0?Row{}:hits[0];
        if(i64(d)*wheel<=wnd.q){
            Row v{};
            for(int m=0;m<maskCount;m++)
                for(int j=0;j<3;j++)v[j]+=wheelTerms[m].second*hits[m][j];
            return v;
        }
        for(int mask=0;mask<maskCount;mask++)for(int stop=0;stop<=3;stop++){
            bool exact=stop>=__builtin_popcount(unsigned(mask));
            if(!exact&&(sign>0)!=(stop%2==1))continue;
            Row u{};bool valid=true;
            for(int sub=mask;;sub=(sub-1)&mask){
                if(__builtin_popcount(unsigned(sub))<=stop){
                    int t=wheelTerms[sub].first;
                    if(i64(t)*d>wnd.q){valid=false;break;}
                    for(int j=0;j<3;j++)u[j]+=wheelTerms[sub].second*hits[sub][j];
                }
                if(sub==0)break;
            }
            if(sign>0)for(int bit=1;bit<=full;bit<<=1)if(!(mask&bit)){
                if(i64(wheelTerms[bit].first)*d>wnd.q){
                    // A missing singleton can consume the entire d-row.
                    u={};break;
                }
                for(int j=0;j<3;j++)u[j]-=hits[bit][j];
            }
            if(valid)for(int j=0;j<3;j++)
                best[j]=sign>0?std::max(best[j],u[j]):std::min(best[j],u[j]);
        }
        return best;
    }
    Value solve(int d,int limit,int sign){
        ++nodes;
        Row h=weighted(d,sign);
        Value ans;
        for(int k=0;k<3;k++){
            ans.s[k]=sign*h[k];
            if(centered){
                Z err=Z(d)*h[k]-mass[k];if(err<0)err=-err;
                Z top=(sign*mass[k]-err)*scale;
                ans.lower[k]=down(top,d);ans.upper[k]=-down(-top,d);
            }
        }
        for(int i=0;i<limit;i++){
            i64 next=i64(d)*ps[i];
            if(next>wnd.q)break;
            if(sign<0&&i&&next*ps[i-1]>wnd.q)break;
            Value branch=solve(next,i,-sign);
            if(sign<0)branch.positive();
            ans.plus(branch);
        }
        return ans;
    }
    void run(int cap,bool trace){
        for(int p:{2,3,5})if(wheel%p==0){
            int old=wheelTerms.size();
            for(int i=0;i<old;i++)wheelTerms.push_back({wheelTerms[i].first*p,-wheelTerms[i].second});
        }
        ps=primes(cap);
        ps.erase(std::remove_if(ps.begin(),ps.end(),[&](int p){return wheel%p==0;}),ps.end());
        mass=weighted(1,1);
        Value sum;sum.s=mass;
        for(int k=0;k<3;k++)sum.lower[k]=sum.upper[k]=centered?mass[k]*scale:0;
        std::array<int,3> z{},zc{};Row at{},next{};
        std::array<bool,3> failed{},cfail{};
        for(int i=0;i<int(ps.size());i++){
            auto v=solve(ps[i],i,-1);sum.plus(v);
            for(int k=0;k<3;k++){
                if(v.s[k]>0)throw std::logic_error("positive first-prime debit");
                if(!failed[k]&&sum.s[k]<=0){failed[k]=true;z[k]=ps[i]-1;next[k]=sum.s[k];}
                else if(!failed[k])at[k]=sum.s[k];
                if(centered){
                    if(sum.lower[k]<=0&&sum.upper[k]>0)throw std::runtime_error("uncertain centered sign");
                    if(!cfail[k]&&sum.upper[k]<=0){cfail[k]=true;zc[k]=ps[i]-1;}
                }
            }
            if(trace){std::cout<<"P "<<ps[i];for(auto s:sum.s)std::cout<<" "<<str(s);std::cout<<"\n";}
        }
        for(int k=0;k<3;k++){
            if(!failed[k]){z[k]=cap;next[k]=sum.s[k];}
            if(!cfail[k])zc[k]=cap;
            std::cout<<"R "<<k<<" "<<z[k]<<" "<<str(at[k])<<" "<<str(next[k])<<" "<<zc[k]<<" "<<str(sum.s[k])<<"\n";
        }
        std::cout<<"A "<<queries<<" "<<max_support<<" "<<nodes<<" 0\n";
    }
};
int main(int argc,char** argv){
    if(argc!=8)return 2;
    i64 n=std::stoll(argv[1]),m=std::stoll(argv[2]),q=std::stoll(argv[3]);
    int cap=std::stoi(argv[4]),wheel=std::stoi(argv[5]);bool cent=std::stoi(argv[6]),trace=std::stoi(argv[7]);
    if(q>(1LL<<30)||q<cap||m<1||n<2)return 2;
    i64 l=n*n,u=(n+m)*(n+m)-1;
    Engine e{{n,m,l,u,u-l,q},{},wheel,cent};
    e.run(cap,trace);
    return 0;
}
