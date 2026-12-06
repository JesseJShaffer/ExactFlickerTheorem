// Weighted bilateral census on physical lower-coordinate intervals.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <string>
using Wide=__int128_t;
// The two signed limbs store high*radix+low. Under the fixed frame bounds,
// each uncarried limb is below 10^35, including signed Geode totals.
constexpr Wide radix=1000000000000000000LL;
struct Big{
    Wide high=0,low=0;
    Big()=default;
    Big(Wide x):high(x/radix),low(x%radix){}
    Big& operator+=(const Big& b){high+=b.high;low+=b.low;return *this;}
    Big operator*(std::int64_t n)const{Big b=*this;b.high*=n;b.low*=n;return b;}
};
std::string digits(Wide x){std::string s;do{s.push_back(char('0'+x%10));x/=10;}while(x);std::reverse(s.begin(),s.end());return s;}
std::ostream& operator<<(std::ostream& os,Big v){
    v.high+=v.low/radix;v.low%=radix;
    if(v.high<0||(v.high==0&&v.low<0)){os<<'-';v.high=-v.high;v.low=-v.low;}
    if(v.low<0){--v.high;v.low+=radix;}
    if(!v.high)return os<<digits(v.low);
    std::string lo=digits(v.low);return os<<digits(v.high)<<std::string(18-lo.size(),'0')<<lo;
}
using I=std::int64_t;
constexpr int layers=10, cap=4096;
using Mass=std::array<Big,layers>;
using OMC=std::array<I,6>;
std::vector<int> owner;
std::vector<unsigned char> ranks;
I root(I x){I q=0;while((q+1)*(q+1)<=x)++q;return q;}
void coordinate(I x,I p){
    I t=x/6,r=x%6,u=x/p,s=x%p;
    assert(6*t+r==p*u+s&&p*u+s==x);
    assert((t/p)*(6*p)+(t%p)*6+r==x);
}
I choose(I r,I j){if(r<j)return 0;I v=1;for(I k=1;k<=j;++k)v=v*(r+1-k)/k;return v;}
void add(Mass& a,const Mass& b,I scale=1){for(int k=0;k<layers;k++)a[k]+=b[k]*scale;}
void emit(const Mass& a){for(auto& v:a)std::cout<<' '<<v;}
Mass weights(I x,I width){
    assert(x>=0&&x<=width);
    Mass w{};w[0]=1;w[1]=Wide(x)*(width-x);
    std::array<int,4> ns={1,1,1,2},ds={4,3,2,3};
    Wide y=std::min(x,width-x);
    for(int k=0;k<4;++k){
        Wide R=(width/2)*ns[k]/ds[k],v=std::min(y,R);
        w[2+k]=v*v*(3*R-2*v);
        w[6+k]=v*v*v*(10*R*R-15*R*v+6*v*v);
    }
    return w;
}
void count(OMC& a,bool low,bool high){++a[0];a[1]+=low;a[2]+=high;a[3]+=low&&!high;a[4]+=!low&&!high;a[5]+=low&&high;}
void validate(const OMC& a){assert(a[1]==a[3]+a[5]&&a[5]==a[1]+a[2]+a[4]-a[0]);}
struct Divisor{int d,deg,pmax;};
struct Moment{Divisor left,right;int lo,end,period;Mass actual{};};
std::vector<Divisor> admissible(){
    std::vector<Divisor> result={{1,0,0}};
    for(int d=17;d<=cap;d+=2){int rem=d,deg=0,largest=0;bool good=true;
        while(rem>1){int p=owner[rem/2]?owner[rem/2]:rem;rem/=p;if(p<=13||rem%p==0){good=false;break;}++deg;largest=p;}
        if(good)result.push_back({d,deg,largest});
    }return result;
}
std::vector<int> products(int x){
    std::vector<int> d={1};int rest=x;
    while(rest>1){
        int p=owner[rest/2]?owner[rest/2]:rest;
        if(I(p)*p>x||p>cap)break;
        assert(p>13);int n=d.size();
        for(int i=0;i<n;++i)if(d[i]<=cap/p)d.push_back(d[i]*p);
        do{rest/=p;}while(rest%p==0);
    }return d;
}
int coincident_sources(int left,int right){
    int product=1;
    while(left>1){
        int p=owner[left/2]?owner[left/2]:left;
        if(right%p==0)product*=p;
        left/=p;
    }
    return product;
}
struct Channel{OMC card{};Mass total{},witness{},p5{},p7{};};
void record(Channel& c,int a,int b,const Mass& w){
    int x=ranks[a/2],y=ranks[b/2],r=x+y;
    I f5=(r?-9*choose(r-1,5):9)+choose(x,2)*choose(y,2)*(r-5);
    I f7=(r?-16*choose(r-1,7):16)+choose(x,3)*choose(y,3)*(r-7);
    bool pa=!owner[a/2],pb=!owner[b/2];assert((r==0)==(pa&&pb));assert(f5<=9*(pa&&pb)&&f7<=16*(pa&&pb));
    count(c.card,pa,pb);add(c.total,w);if(pa&&pb)add(c.witness,w);add(c.p5,w,f5);add(c.p7,w,f7);
}
void frame(int E,bool twins){
    const int anchor=twins?1036800:2,end=twins?1999998:E/2,first=anchor+1,width=end-anchor;
    auto bank=admissible();std::map<std::pair<int,int>,int> idx;
    std::vector<Moment> moments;std::set<int> endpoints;
    for(auto a:bank)for(auto b:bank){
        if(a.d*b.d>cap)break;
        int common=coincident_sources(a.d,b.d);if((twins?2:E)%common)continue;
        int lo=std::max(first,a.pmax*a.pmax),hi=end;
        if(twins)lo=std::max(lo,b.pmax*b.pmax-2);else hi=std::min(hi,E-b.pmax*b.pmax+1);
        if(lo>=hi)continue;
        idx[{a.d,b.d}]=moments.size();moments.push_back({a,b,lo,hi,a.d/common*b.d,{}});
        endpoints.insert(lo);endpoints.insert(hi);
    }
    // Complete first possible marked supports for the two non-additive corrections.
    // Also repeat three low-product cells by an independent residue-progression walk.
    std::vector<Moment> marks;
    const std::array<int,6> primes={17,19,23,29,31,37};
    for(int n:{4,6})for(int mask=0;mask<(1<<n);++mask){
        if(__builtin_popcount(static_cast<unsigned>(mask))!=n/2)continue;
        Divisor a{1,0,0},b{1,0,0};
        for(int i=0;i<n;++i){auto& side=(mask&(1<<i))?a:b;side.d*=primes[i];++side.deg;side.pmax=primes[i];}
        int lo=std::max(first,a.pmax*a.pmax),hi=end;
        if(twins)lo=std::max(lo,b.pmax*b.pmax-2);else hi=std::min(hi,E-b.pmax*b.pmax+1);
        if(lo<hi){marks.push_back({a,b,lo,hi,a.d*b.d,{}});endpoints.insert(lo);endpoints.insert(hi);}
    }
    const auto markers=marks.size();
    for(auto pair:{std::pair<int,int>{17,1},{17,19},{43,53}})marks.push_back(moments.at(idx.at(pair)));
    for(auto& m:marks){
        int shift=twins?-2:E;
        I residue=0;
        while((residue-shift)%m.right.d)residue+=m.left.d;
        assert(residue<m.period);
        I first_hit=residue+((std::max<I>(0,m.lo-residue)+m.period-1)/m.period)*m.period;
        for(I a=first_hit;a<m.end;a+=m.period){
            I b=twins?a+2:E-a;
            bool head=a>13&&b>13;
            for(int p:{2,3,5,7,11,13})head=head&&a%p&&b%p;
            if(head)add(m.actual,weights(a-anchor,width));
        }
    }
    std::map<int,Mass> prefix;auto next=endpoints.begin();Mass cum{};
    Channel strict{},seeds{};std::array<OMC,4> masks{};OMC native{};
    std::vector<I> units((width+30029)/30030);int sq=root(first);
    std::array<I,4> adj{};
    for(int a=first;a<end;a+=2){
        int b=twins?a+2:E-a;coordinate(a,30030);coordinate(b,30030);
        while(next!=endpoints.end()&&*next<=a){prefix[*next]=cum;++next;}
        while((sq+1)*(sq+1)<=a)++sq;
        bool pa=!owner[a/2],pb=!owner[b/2];count(native,pa,pb);
        if((!pa&&owner[a/2]<=13)||(!pb&&owner[b/2]<=13))continue;
        auto w=weights(a-anchor,width);
        if(a<=13||b<=13){record(seeds,a,b,w);continue;}
        ++units[(a-first)/30030];record(strict,a,b,w);add(cum,w);
        count(masks[2*(a%4==3)+(a>sq*(sq+1))],pa,pb);
        if(!twins){bool pc=!owner[(b+2)/2];++adj[2*(pa&&pb)+(pa&&pc)];}
        for(int l:products(a))for(int r:products(b))if(l*r<=cap){const auto it=idx.find({l,r});assert(it!=idx.end());add(moments[it->second].actual,w);}
    }
    while(next!=endpoints.end()){prefix[*next]=cum;++next;}
    int per=1;for(int p:{2,3,5,7,11,13})per*=p-((twins?2:E)%p?2:1);
    for(int j=0;j<(end-first)/30030;++j)assert(units[j]==per);
    std::cout<<"F "<<E<<' '<<twins<<' '<<first<<' '<<end<<' '<<per<<' '<<(end-first)/30030<<' '<<(end-first)%30030<<' '<<first%30030<<'\n';
    auto show=[&](const char* label,const OMC& o){validate(o);std::cout<<label;for(I a:o)std::cout<<' '<<a;std::cout<<'\n';};
    show("N",native);show("S",strict.card);show("H",seeds.card);
    assert(strict.card[5]+seeds.card[5]==native[5]);
    for(auto x:masks)show("M",x);
    if(!twins){std::cout<<"A";for(auto n:adj)std::cout<<' '<<n;std::cout<<'\n';}
    for(Channel* c:{&strict,&seeds}){std::cout<<"T";for(auto w:{c->total,c->witness,c->p5,c->p7})emit(w);std::cout<<'\n';}
    for(std::size_t k=0;k<marks.size();++k){
        auto& m=marks[k];auto expected=prefix.at(m.end);add(expected,prefix.at(m.lo),-1);
        if(k>=markers){
            auto& orig=moments.at(idx.at({m.left.d,m.right.d}));
            for(int j=0;j<layers;++j){
                auto a=m.actual[j],b=orig.actual[j];
                assert((a.high-b.high)+(a.low-b.low)/radix==0&&(a.low-b.low)%radix==0);
            }
        }else{
            std::cout<<"X "<<m.left.d<<' '<<m.right.d<<' '<<m.left.deg<<' '<<m.period;
            emit(m.actual);emit(expected);std::cout<<'\n';
        }
    }
    for(auto& m:moments){
        auto expected=prefix.at(m.end);add(expected,prefix.at(m.lo),-1);
        std::cout<<"D "<<m.left.d<<' '<<m.right.d<<' '<<m.left.deg<<' '<<m.right.deg<<' '<<m.period;
        emit(m.actual);emit(expected);std::cout<<'\n';
    }
}
int main(){
    int maximum=50000002;owner.assign(maximum/2+1,0);ranks.assign(maximum/2+1,0);
    for(int p=3;I(p)*p<=maximum;p+=2)if(!owner[p/2]){
        for(I x=I(p)*p;x<=maximum;x+=2*p){coordinate(x,p);if(!owner[x/2])owner[x/2]=p;++ranks[x/2];}
    }
    frame(2000000,false);frame(20000000,false);frame(0,true);frame(50000000,false);
}
