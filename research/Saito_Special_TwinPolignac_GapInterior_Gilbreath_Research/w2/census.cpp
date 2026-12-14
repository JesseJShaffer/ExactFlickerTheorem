// Post-opening receivers. The census code is excluded from the prospective sandbox.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using I=long long;
std::vector<int> primes(int cap){
    std::vector<char> marked(cap+1);std::vector<int> out;
    for(int k=2;k<=cap;k++)if(!marked[k]){out.push_back(k);for(I j=I(k)*k;j<=cap;j+=k)marked[j]=1;}return out;
}
int sqroot(I u){int p=1;while(I(p+1)*(p+1)<=u)p++;return p;}
struct GeodePost{
    I L,U;int W;
    void run(){
        int lim=U-L+210,z=sqroot(U+210);
        std::vector<unsigned char> rank(lim+1),notprime(lim+1);
        std::vector<int> prime=primes(z);
        for(int p:prime){
            int start=(p-L%p)%p;
            for(int j=start;j<=lim;j+=p)if(W%p!=0)rank[j]++;
        }
        // Independent membership sieve starts at p^2 and includes wheel primes.
        for(auto it=prime.rbegin();it!=prime.rend();it++){
            int p=*it;I start=std::max(I(p)*p,(L+p-1)/p*p);
            for(I m=start;m<=L+lim;m+=p)notprime[m-L]=1;
        }
        std::vector<char> admiss(W);for(int r=0;r<W;r++)admiss[r]=std::gcd(r,W)==1;
        for(int d:{2,4,6,12,30,210}){
            I hist[2][10][10]={};I direct[2]={};
            for(int j=0;j<U-L;j++){
                I x=L+j;int r=x%W;
                if(!admiss[r]||!admiss[(r+d)%W])continue;
                int a=rank[j],b=rank[j+d],chir=(x%4==3);
                if(a>=10||b>=10)throw std::runtime_error("extend histogram");
                hist[chir][a][b]++;
                if(!notprime[j]&&!notprime[j+d])direct[chir]++;
            }
            for(int c=0;c<2;c++){
                if(hist[c][0][0]!=direct[c])throw std::runtime_error("incompatible prime masks");
                for(int i=0;i<10;i++)for(int j=0;j<10;j++)if(hist[c][i][j])
                    std::cout<<"H "<<L<<' '<<U<<' '<<W<<' '<<d<<' '<<c<<' '<<i<<' '<<j<<' '<<hist[c][i][j]<<'\n';
            }
        }
    }
};
struct Segment{
    I L;int maxq=1<<20;
    std::vector<int> least;std::vector<unsigned char> order;
    Segment(I anchor):L(anchor){
        int cap=maxq+211;std::vector<int> rem(cap);least.resize(cap);order.resize(cap);
        for(int i=0;i<cap;i++){rem[i]=L+i;least[i]=rem[i];}
        for(int p:primes(sqroot(L+cap))){
            for(int i=(p-L%p)%p;i<cap;i+=p){
                least[i]=std::min(least[i],p);
                do{rem[i]/=p;order[i]++;}while(rem[i]%p==0);
            }
        }
        for(int i=0;i<cap;i++)if(rem[i]>1)order[i]++;
    }
};
I choose(int n,int k){if(n<k)return 0;I t=1;for(int j=1;j<=k;j++)t=t*(n-j+1)/j;return t;}
int main(){
    GeodePost{1036800,2000000,30030}.run();GeodePost{10000000,20000000,510510}.run();
    std::array<std::array<std::array<I,6>,12>,12> weights{};
    for(int a=0;a<12;a++)for(int b=0;b<12;b++){
        int r=a+b;auto bon=[&](int deg){return r? -choose(r-1,deg):1;};
        weights[a][b]={(4-r)*((1-r)*(5-r)+2*a*b)/2,bon(3),
         9*bon(5)+choose(a,2)*choose(b,2)*(r-5),bon(5),
         16*bon(7)+choose(a,3)*choose(b,3)*(r-7),bon(7)};
    }
    std::vector<int> ps=primes(997);I L;int Q,d,z0,z1,zmax;I oldL=0;
    std::vector<int> least;std::vector<unsigned char> order;
    while(std::cin>>L>>Q>>d>>z0>>z1>>zmax){
        if(L!=oldL){Segment s(L);least=std::move(s.least);order=std::move(s.order);oldL=L;}
        for(int z:{z0,z1}){
            std::vector<unsigned char> struck(Q+1);
            // F37 paired progression marks check the independent one-arm LPF lists.
            for(int p:ps){if(p>z)break;
                for(int t:{0,d}){if(t==d && d%p==0)continue;
                    int s=p-(L+t)%p;for(int i=s;i<=Q;i+=p)struck[i]=1;}
            }
            I counts[2]={},tent[2]={};int maxa=0,maxb=0,maxboth=0;
            for(int i=1;i<=Q;i++){
                bool good=least[i]>z&&least[i+d]>z;
                if(good==bool(struck[i]))throw std::runtime_error("rough-lock failure");
                if(good){int c=(L+i)%4==3;counts[c]++;tent[c]+=std::min(i,Q-i);maxa=std::max(maxa,int(order[i]));maxb=std::max(maxb,int(order[i+d]));maxboth=std::max(maxboth,int(order[i]+order[i+d]));}
            }
            std::cout<<"R "<<L<<' '<<Q<<' '<<d<<' '<<z<<' '<<counts[0]<<' '<<counts[1]<<' '<<tent[0]<<' '<<tent[1]<<' '<<maxa<<' '<<maxb<<' '<<maxboth<<'\n';
        }
        if(L!=1000000)continue;
        std::vector<unsigned char> ranks(Q+d+1);
        for(int p:ps){if(p>zmax)break;
            int s=p-L%p;for(int i=s;i<=Q+d;i+=p)ranks[i]++;
            I hist[12][12]={};
            for(int i=1;i<=Q;i++){if(ranks[i]>=12||ranks[i+d]>=12)throw std::runtime_error("prefix rank");hist[ranks[i]][ranks[i+d]]++;}
            std::array<I,6> sums{};
            for(int a=0;a<12;a++)for(int b=0;b<12;b++)for(int k=0;k<6;k++)sums[k]+=hist[a][b]*weights[a][b][k];
            std::cout<<"M "<<L<<' '<<Q<<' '<<d<<' '<<p<<' '<<hist[0][0];for(I v:sums)std::cout<<' '<<v;std::cout<<'\n';
        }
    }
}
