// Exact physical prime-power enumeration, with fixed-point analytic proposal moments.
// The Python receiver encloses each approximation, keeping integer bins auditable.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U=std::uint64_t;
using V=__uint128_t;
using I=__int128_t;
constexpr U Q=U(1)<<56,T=4096;
struct Knot{U log,inv,inv2;};
std::array<Knot,T> table;
struct Cell{
    U count=0, chiral1=0, highpowers=0;
    std::array<I,8> sums{};
};
std::array<std::array<Cell,3>,109> ledger{};
U log2unit,logD,D;
std::vector<int> characters;
void print_wide(I i){
    if(i<0){std::cout<<'-';i=-i;}
    if(i>=10)print_wide(i/10);
    std::cout<<int(i%10);
}
U mul(U a,U b){return V(a)*b/Q;}
int jacobi(U a,U b){
    int s=1;
    while(a){while((a&1)==0){a/=2;if(b%8==3||b%8==5)s=-s;}
        if((a&b&3)==3)s=-s;
        std::swap(a,b);a%=b;
    }
    return b==1?s:0;
}
void book(U n,U p,U exponent){
    U k=63-__builtin_clzll(n),base=U(1)<<k,index=(n-base)*T/base;
    U anchor=base*(T+index);
    U t=V(n*T-anchor)*Q/anchor;
    U t2=mul(t,t),t3=mul(t,t2),t4=mul(t,t3);
    U l=k*log2unit+table[index].log+t-t2/2+t3/3-t4/4;
    U y=V(36)*l*Q/logD;
    U cell=y/Q,frac=y%Q;
    // Endpoint D cubed can exceed the last interval by some ticks.
    assert(cell<=108);
    auto& entry=ledger[cell][(exponent%2?characters[p%D]:(characters[p%D]?1:0))+1];
    ++entry.count;entry.chiral1+=(n%4==1);entry.highpowers+=(exponent>1);
    U inv=(k%2?table[index].inv2:table[index].inv);
    U corr=Q-t/2+3*t2/8-5*t3/16+35*t4/128;
    V price=((V(l)*mul(inv,corr))>>42)/(U(1)<<(k/2))/exponent;
    if(entry.count==1)std::cout<<"A "<<n<<' '<<p<<' '<<exponent<<' '<<cell<<' '<<(exponent%2?characters[p%D]:(characters[p%D]?1:0))<<' '<<y<<' '<<U(price>>14)<<'\n';
    V m=price;
    for(size_t j=0;j<8;++j){entry.sums[j]+=I(m);m=m*frac/Q;}
}
int main(int argc,char**argv){
    bool extra=argc==2 && std::string(argv[1])=="--extra";
    assert(argc==1 || extra);
    std::cin>>D>>logD>>log2unit;
    assert(D%4==3&&D<=1723&&D>=163);
    for(auto& t:table)std::cin>>t.log>>t.inv>>t.inv2;
    characters.resize(D);for(U v=0;v<D;++v)characters[v]=jacobi(v,D);
    // Euler-criterion product independently checks every Jacobi residue, including nonunits.
    std::vector<U> conductor_primes;
    U left=D;
    for(U p=2;p<=left;++p)if(left%p==0){
        left/=p;assert(left%p!=0);conductor_primes.push_back(p);
    }
    assert(left==1);
    for(U v=0;v<D;++v){
        int sign=1;
        for(U p:conductor_primes){
            U a=v%p,out=1;
            for(U e=(p-1)/2;e;e>>=1){if(e&1)out=out*a%p;a=a*a%p;}
            assert(out==0 || out==1 || out==p-1);sign*=out==0?0:out==1?1:-1;
        }
        assert(characters[v]==sign);
    }
    U top=D*D*D,square=D*D,root=1;while((root+1)*(root+1)<=top)++root;
    std::vector<bool> mask(root+1,true);std::vector<U> primes;
    for(U p=2;p<=root;++p)if(mask[p]){
        primes.push_back(p);for(U x=p*p;x<=root;x+=p)mask[x]=false;
    }
    for(U p:primes)for(U n=p*p,e=2;n<=top;++e){
        bool primary=(n<=D/n || n>square);
        if(primary!=extra)book(n,p,e);
        if(n>top/p)break;
        n*=p;
    }
    U lowEnd=1;while((lowEnd+1)*(lowEnd+1)<=D)++lowEnd;
    if(!extra)for(U p:primes)if(p<=lowEnd)book(p,p,1);
    // Physical Pven-prime lanes above 2, each segment anchored to its source coordinate.
    constexpr U block=U(1)<<19;std::vector<unsigned char> composite(block);
    U start=extra?((lowEnd+1)|1):square+2;
    if(extra)top=square;
    for(U lo=start;lo<=top;lo+=2*block){
        U size=std::min(block,(top-lo)/2+1),hi=lo+2*(size-1);
        std::fill(composite.begin(),composite.begin()+size,0);
        for(U p:primes){
            if(p*p>hi)break;
            if(p==2)continue;
            U q=(lo+p-1)/p;if(q%2==0)++q;
            U a=std::max(p*p,p*q);
            for(U j=(a-lo)/2;j<size;j+=p)composite[j]=1;
        }
        for(U j=0;j<size;++j)if(!composite[j]){
            U p=lo+2*j,t=p/6,r=p%6,u=p/D,rem=p%D;
            assert(6*t+r==D*u+rem&&p==lo+2*j);
            book(p,p,1);
        }
    }
    for(size_t j=0;j<ledger.size();++j)for(size_t i=0;i<3;++i){
        auto& c=ledger[j][i];if(!c.count)continue;
        std::cout<<j<<' '<<int(i)-1<<' '<<c.count<<' '<<c.chiral1<<' '<<c.highpowers;
        for(auto m:c.sums){std::cout<<' ';print_wide(m);}
        std::cout<<'\n';
    }
}
