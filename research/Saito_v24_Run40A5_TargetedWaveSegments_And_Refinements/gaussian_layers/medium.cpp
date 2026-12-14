#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=uint64_t;
using Cell=std::array<unsigned,9>;
struct Address{U value; Cell factors{}; unsigned count=0;};
using Row=std::array<U,12>;
void require(bool pred,const char* s){if(!pred)throw std::logic_error(s);}
U root(U x){
    if(!x)return 0;
    U s=U(1)<<((64-__builtin_clzll(x)+1)/2);
    while(true){U t=(s+x/s)/2;if(t>=s)return s;s=t;}
}
std::vector<unsigned> bank(unsigned n){
    std::vector<bool> crossed(n+1);std::vector<unsigned> p;
    for(unsigned q=2;q<=n;++q)if(!crossed[q]){
        if(q%4==1)p.push_back(q);
        if(q<=n/q)for(unsigned i=q*q;i<=n;i+=q)crossed[i]=true;
    }
    return p;
}
std::vector<Address> fan(U n,const std::vector<unsigned>& p){
    U low=n*n,high=(n+1)*(n+1);
    std::vector<Address> v;std::vector<int> ids(2*n,-1);
    for(int j=0;j<=8;++j){
        int64_t a=int64_t(n)-j;U ab=a<0?-a:a,sq=ab*ab;
        if(sq>=high)continue;
        U k=low>=sq?root(low-sq)+1:1,end=root(high-1-sq);
        for(;k<=end;++k)if(((ab^k)&1)&&std::gcd(ab,k)==1){
            U m=sq+k*k,idx=m-low-1;require(idx<ids.size(),"address range");
            if(ids[idx]==-1){ids[idx]=0;v.push_back({m});}
        }
    }
    std::sort(v.begin(),v.end(),[](const Address& x,const Address& y){return x.value<y.value;});
    for(size_t i=0;i<v.size();++i)ids[v[i].value-low-1]=int(i);
    for(U q:p){
        if(q>n)break;
        U u=low/q+1;u+=(5-u%4)%4;
        for(U m=q*u;m<high;m+=4*q){
            auto idx=m-low-1;require(idx<ids.size(),"source range");
            int i=ids[idx];if(i<0)continue;
            auto& x=v[size_t(i)];require(x.count<x.factors.size()&&q*(m/q)+m%q==m&&m%q==0,"source carrier");
            x.factors[x.count++]=q;
        }
    }
    return v;
}
struct Local{
    U width,block=UINT64_MAX,zeros=0,p5=0,p7=0,G5=0,G7=0;
    explicit Local(U s):width(s){}
    void flush(){G5+=zeros>p5/15?zeros-p5/15:0;G7+=zeros>p7/28?zeros-p7/28:0;zeros=p5=p7=0;}
    void add(U m,unsigned r){
        if(m/width!=block){flush();block=m/width;}
        zeros+=(r==0);p5+=(r==4)+20*(r==7)+105*(r==8);p7+=(r==6);
    }
};
struct Mask{
    // U6 at previous rank 0..7 is 21,0,0,0,0,1,0,0 over 21.
    // Each group's rank-0 contributions are integral; only its rank-5 charges require regrouping.
    U width,base,owners=0,excess=0,nonzero=0,maxpen=0;
    std::vector<std::pair<U,unsigned>> charges;
    Mask(U s,U start):width(s),base(start/s){}
    void add(U m,const Cell& c,unsigned r){
        if(r)++owners;
        if(r>=6)charges.emplace_back(m/width-base,c[5]);
    }
    void finish(){
        std::sort(charges.begin(),charges.end());
        for(size_t i=0;i<charges.size();){size_t j=i+1;while(j<charges.size()&&charges[j]==charges[i])++j;
            U v=j-i;excess+=v/21;maxpen=std::max(maxpen,v);++nonzero;i=j;}
    }
};
void write32(std::ostream& out,U x){
    require(x<=UINT32_MAX,"output width");for(unsigned b=0;b<4;++b)out.put(char(x>>(8*b)));
}
void visit(const Row& row,const std::vector<Address>& v,const std::vector<unsigned>& ps,std::ostream& out){
    auto [n,seg,lo,hi,w,priorFan,priorHead,priorPhi,priorMed,priorSingle,priorTail,priorPrime]=row;
    require(w>0&&hi>=lo,"segment");U length=hi-lo,lastHead=1;
    for(unsigned q:{2,3,5,7,11,13,17,19,23})if(w%q==0)lastHead=q;
    auto from=std::upper_bound(ps.begin(),ps.end(),lastHead);
    auto toMed=std::upper_bound(ps.begin(),ps.end(),std::min(n,std::max(lastHead,length)));
    U naive=0;for(auto it=from;it<toMed;++it)naive+=(length+*it-1)/ *it;
    auto afterTail=std::upper_bound(ps.begin(),ps.end(),n);
    U tail=std::distance(toMed,afterTail);
    auto pos=[&](U m){return std::lower_bound(v.begin(),v.end(),m,[](const Address& a,U b){return a.value<b;});};
    auto begin=pos(lo),end=pos(hi);
    U raw=end-begin,head=0,prime=0,med=0,single=0;
    std::array<U,9> ranks{};
    std::array<Local,4> bl={Local(UINT64_MAX),Local(24),Local(210),Local(2310)};
    std::array<Mask,2> masks={Mask(64,lo),Mask(w,lo)};
    for(auto it=begin;it!=end;++it){
        auto &a=*it;U m=a.value;require((m/w)*w+m%w==m,"wave carrier");
        if(std::gcd(m,w)>1){++head;continue;}
        unsigned r=0;while(r<a.count&&a.factors[r]<=length)++r;
        require(r<ranks.size(),"rank horizon");++ranks[r];med+=(r>0);prime+=(a.count==0);single+=(r==0&&a.count>0);
        for(auto &b:bl)b.add(m,r);
        for(auto &mask:masks)mask.add(m,a.factors,r);
    }
    U phi=raw-head;
    require(phi==med+single+prime&&med<=naive&&single<=tail,"invariant");
    if(seg<12)require(raw==priorFan&&head==priorHead&&phi==priorPhi&&med==priorMed&&single==priorSingle&&tail==priorTail,"deep layer parity");
    require(prime==priorPrime,"independent prime parity");
    for(U x:{n,seg,lo-n*n,hi-n*n,w,lastHead,raw,head,phi,med,single,tail,prime,naive})write32(out,x);
    for(U r:ranks)write32(out,r);
    for(auto &b:bl){b.flush();require(b.G5<=ranks[0]&&b.G7<=ranks[0],"Geode ceiling");write32(out,b.G5);write32(out,b.G7);}
    for(auto &m:masks){m.finish();require(m.owners==med,"masked owners");for(U x:{m.owners+m.excess,m.nonzero,m.maxpen})write32(out,x);}
}
int main(int argc,char** argv){
    if(argc!=3)return 2;
    auto ps=bank(1000000);std::ifstream in(argv[1],std::ios::binary);std::ofstream out(argv[2],std::ios::binary);
    U prev=0;std::vector<Address> a;Row r{};
    while(in.read(reinterpret_cast<char*>(r.data()),sizeof(r))){
        if(r[0]!=prev){require(r[0]>prev,"shell order");a=fan(r[0],ps);prev=r[0];}
        visit(r,a,ps,out);
    }
    require(in.eof()&&in.gcount()==0&&out.good(),"stream");
}
