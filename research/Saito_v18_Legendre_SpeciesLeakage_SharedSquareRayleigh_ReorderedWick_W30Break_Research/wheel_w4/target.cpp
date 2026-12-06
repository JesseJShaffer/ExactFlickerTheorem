// Two targeted W=30 receivers: odd-slot least factors and 4-bit wheel counters.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U=std::uint64_t;using I=std::int64_t;
const int r30[8]={1,7,11,13,17,19,23,29};
const int delta[8]={6,4,2,4,2,4,6,2};
std::vector<int> ps;int ind[30],packrank[30];
void init(int n){
    std::vector<bool> is(n+1,true);
    for(int j=2;j<=n;j++)if(is[j]){ps.push_back(j);if(j<=n/j)for(int f=j*j;f<=n;f+=j)is[f]=false;}
    std::fill(std::begin(ind),std::end(ind),-1);
    for(int k=0;k<8;k++)ind[r30[k]]=k;
    for(int r=0;r<30;r++)packrank[r]=std::upper_bound(r30,r30+8,r)-r30;
}
I rank30(I m){return m/30*8+packrank[m%30];}
struct Answer {int n,wh,C=0,q=0,strict=0,bad=0;I first=0;std::vector<I> fac;};
void finish(Answer& a,const std::vector<int>& hist){
    if(!a.C)return;
    int s=0;for(int i=int(ps.size())-1;i>=0;i--){
        if(s+hist[i]>a.C/10){a.q=ps[i];a.strict=s;return;}s+=hist[i];
    }
    throw std::logic_error("quantile");
}
void factors(Answer&a){if(!a.first)return;I x=a.first;
    for(int p:ps){if(I(p)*p>x)break;while(x%p==0){a.fac.push_back(p);x/=p;}}
    if(x>1)a.fac.push_back(x);
}
Answer lpf(int n){
    I l=I(n)*n,u=l+2*n,first=(l+1)|1;
    std::vector<unsigned> mark(n);
    for(int p:ps){
        if(p>n)break;if(p<=2)continue;
        I t=l/p+1;if(!(t%2))++t;
        for(;t<=u/p;t+=2){
            I i=(p*t-first)/2;unsigned v=mark[i];
            mark[i]=v?(v|0x80000000U):(unsigned(p)|(t%p==0?0x80000000U:0));
        }
    }
    std::vector<int> hist(ps.size());std::vector<int> id(n+1);
    for(size_t i=0;i<ps.size()&&ps[i]<=n;++i)id[ps[i]]=i;
    Answer ans{n,30};
    for(int i=0;i<n;i++)if(mark[i]&&ind[(first+2LL*i)%30]>=0){
        ++ans.C;++hist[id[mark[i]&0x7fffffffU]];
    }
    finish(ans,hist);
    for(int i=0;i<n;++i){I m=first+2LL*i;unsigned code=mark[i];
        if(ind[m%30]>=0 && (code>>31) && int(code&0x7fffffffU)>ans.q){
            if(!ans.first)ans.first=m;++ans.bad;}
    }factors(ans);return ans;
}
bool rough(I x,int q){
    for(int p:ps){if(p>=q||I(p)*p>x)break;if(!(x%p))return false;}return x>=q;
}
Answer nibble(int n,bool mutate){
    I l=I(n)*n,u=l+2*n;I origin=rank30(l),sz=rank30(u)-origin;
    std::vector<U> packed((sz+15)/16);std::vector<int> hist(ps.size());
    Answer out{n,30};
    // One count for every distinct sieving prime. Sixteen distinct primes >=7
    // already exceed the largest address allowed by this receiver.
    I product=1;int kmax=0;for(int p:ps)if(p>=7){if(product>u/p)break;product*=p;++kmax;}
    assert(kmax<=15);
    for(size_t i=3;i<ps.size();++i){
        int p=ps[i];if(p>n)break;
        I v0=l/p+1,last=u/p;
        // Quotient residues independently identify eight progressions of physical slots.
        for(int k=0;k<8;++k){
            I v=v0+(30+r30[k]-v0%30)%30;
            I start=rank30(p*v)-1-origin,step=8LL*p;
            for(I j=start;v<=last;v+=30,j+=step){
                assert(j>=0&&j<sz);U &word=packed[j>>4];int shift=4*(j&15);
                if(!((word>>shift)&15))++hist[i];
                word+=U(1)<<shift;
            }
        }
    }
    if(mutate&&sz){
        for(I j=0;j<sz;++j){U &word=packed[j/16];int shift=4*(j%16);
            if(!((word>>shift)&15)){word|=U(1)<<shift;break;}}
    }
    for(I j=0;j<sz;j++)out.C+=((packed[j/16]>>(4*(j%16)))&15)!=0;
    I conserved=0;for(auto x:hist)conserved+=x;
    if(mutate && lpf(n).C!=out.C)throw std::runtime_error("independent LPF rejects altered nibble before emission");
    if(conserved!=out.C)throw std::runtime_error("nibble mutation failed first-owner population conservation");
    finish(out,hist);
    // Independent ordered least-two-prime enumeration, including repeated prime factors.
    for(auto i=std::upper_bound(ps.begin(),ps.end(),out.q);i!=ps.end();++i){
        I p=*i;if(p*p>u/p)break;if(30%p==0)continue;
        for(auto j=i;j!=ps.end();++j){
            I q=*j;if(q*q>u/p)break;if(30%q==0)continue;I pq=p*q;
            for(I v=std::max(q,l/pq+1);v<=u/pq;++v)if(ind[v%30]>=0&&rough(v,q)){
                I m=pq*v;out.bad++;if(!out.first||m<out.first)out.first=m;
            }
        }
    }factors(out);return out;
}
int main(int argc,char**argv){
    if(argc<3)return 2;std::string mode=argv[1];int cap=0;
    for(int i=2;i<argc;i++)cap=std::max(cap,std::stoi(argv[i]));
    if(cap>10000000||cap<2)return 2;init(cap);
    for(int i=2;i<argc;++i){
        int n=std::stoi(argv[i]);if(n<2||n>cap)return 2;
        Answer a;if(mode=="lpf")a=lpf(n);else if(mode=="nibble"||mode=="mutate")a=nibble(n,mode=="mutate");else return 2;
        std::cout<<a.n<<" "<<a.C<<" "<<a.q<<" "<<a.strict<<" "<<a.bad<<" "<<a.first;
        for(I p:a.fac)std::cout<<" "<<p;std::cout<<std::endl;
    }
}
