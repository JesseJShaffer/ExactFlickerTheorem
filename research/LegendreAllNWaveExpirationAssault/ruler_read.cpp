// Common physical shell, four cofactor crests, and nested aligned cuts.
#include "native_bank.hpp"
#include <array>
using Z=__int128;
using I=std::int64_t;
static U cut[1101];
static std::string show(Z x){return x<0?"-"+digits(Big(-x)):digits(Big(x));}
static I price(U p){
    int i=20*(63-__builtin_clzll(p));
    return std::upper_bound(cut+i,cut+i+20,p)-cut-1;
}
constexpr int R=11;
using Mark=std::array<I,R>;
static Mark marks[30030];
struct Window{
    U w,lo,hi;
    I pure=0;
    Z mass=0;
};
static void scan(U n,const std::vector<unsigned> &ps){
    const U X=n*n,Y=X+2*n,m=n/3,H=2*n-m;
    assert(n>=30 && n<=33554432);
    std::vector<Window> windows;
    for(U W:{30,210,2310,30030,510510,9699690,720,5040,40320,362880,3628800,990}){
        U a=(X/W+1)*W,b=(Y+1)/W*W;
        if(a<b)windows.push_back({W,a-X,b-X});
    }
    std::vector<U> rem(2*n+1);
    for(U t=1;t<=2*n;++t)rem[t]=X+t;
    U old=0;
    for(U p:ps){
        if(p>n)break;
        old+=price(p)+1;
        for(U j=X/p+1;j<=Y/p;++j){
            auto &x=rem[p*j-X];
            assert(pulse(p,x));
            do{x/=p;}while(pulse(p,x));
        }
    }
    I primes=0,all=0;
    for(U t=1;t<=2*n;++t){
        const U x=X+t,p=rem[t];
        if(p==1)continue;
        assert(p>n && x/p*p==x);
        const U j=x/p;
        bool isPrime=j==1;
        I read=(j<6?0:sign(j)*price(p));
        primes+=isPrime;all+=read;
        for(auto& z:windows)if(z.lo<=t && t<z.hi){z.pure+=isPrime;z.mass+=read;}
    }
    Z payable[R]={},base[R]={},absval[R]={},gram[R][R]={};
    Mark current={};
    U last=Y+1;
    auto close=[&](){
        for(int i=0;i<R;++i)for(int j=(i<4?0:i);j<=i;++j)
            if(__builtin_add_overflow(gram[i][j],Z(current[i])*current[j],&gram[i][j]))std::abort();
        current={};
    };
    for(U j=2;j<=n;++j){
        const auto &row=marks[j%30030];
        if(row==Mark{})continue;
        assert(row[0]==sign(j)*48);
        for(U p=Y/j;p>X/j;--p){
            assert(n<p && p<=last);
            if(p!=last){close();last=p;}
            U t=j*p-X;
            I length=I(std::min(m,t)-(t<=H?0:t-H));
            I rate=(rem[t]==p?price(p):0);
            if(rate)assert(marks[(X+t)%30030]==row);
            for(int i=0;i<R;++i){
                I e=length*row[i],v=e*(rate-29);
                payable[i]+=e*rate;base[i]+=e*29;
                absval[i]+=(v<0?-v:v);
                current[i]+=v;
            }
        }
    }
    close();
    std::cout<<n<<" "<<old<<" "<<primes<<" "<<all;
    for(int i=0;i<R;++i){
        std::cout<<" "<<show(payable[i])<<" "<<show(base[i])<<" "<<show(absval[i]);
        for(int j=(i<4?0:i);j<=i;++j)std::cout<<" "<<show(gram[i][j]);
    }
    for(auto z:windows)std::cout<<" "<<z.w<<" "<<z.lo<<" "<<z.hi<<" "<<z.pure<<" "<<show(z.mass);
    std::cout<<"\n";
}
int main(int argc,char** argv){
    for(auto& v:cut){std::cin>>v;assert(v);}
    for(auto& a:marks)for(I& v:a){std::cin>>v;assert(-30030<=v && v<=30030);}
    const auto ps=promote(std::stoull(argv[argc-1]));
    for(int i=1;i<argc;++i)scan(std::stoull(argv[i]),ps);
}
