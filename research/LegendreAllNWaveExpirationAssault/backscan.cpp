// Signed upper-mark contrasts across ever wider blocks of shifts.
#include "native_bank.hpp"
using I=std::int64_t;
using Z=__int128;
static U thresholds[1101];
static int bill(U p){
    int j=20*(63-__builtin_clzll(p));
    assert(j>=0 && j+20<=1100 && thresholds[j]<=p && p<thresholds[j+20]);
    return int(std::upper_bound(thresholds+j,thresholds+j+20,p)-thresholds)-1;
}
static std::string out(Z x){return x<0?"-"+digits(Big(-x)):digits(Big(x));}
static void walk(U n,U cap){
    assert(n>=30 && n<=100000000 && cap>0);
    const auto primes=promote(n);
    const U H=2*n-n/25,Y=n*n+2*n,span=n>100000?4194304:262144;
    U layers=U(63-__builtin_clzll(n))+6, m=Y/(1ULL<<layers)+1,i=0,step=0;
    assert(m<=1+n/25);
    I score=0,off=0;
    Z mass=0,raw=0;
    const U L0=m;
    std::vector<Z> prior(layers),unpaid(layers);
    Z leaf=0,whole=0;
    std::vector<int> delay(H);
    auto take=[&](int w){
        auto &v=delay[i%H];
        score+=w-v;
        off+=std::abs(w)-std::abs(v);
        v=w;
        assert(off>=std::abs(score));
        ++i;
        if(i>=H){
            mass+=score;
            raw+=off;
            if(cap>layers){
                leaf+=score;whole+=off;
                if((i-H+1)%L0==0){
                    U blocks=(i-H+1)/L0;
                    for(U j=0;j<layers;++j){
                        if(blocks%2){prior[j]=leaf; unpaid[j]=whole;break;}
                        blocks/=2;
                        if(blocks<=(1ULL<<layers)/4/(1ULL<<j) || (j+1==layers)){
                            std::cout<<n<<" -1 "<<j<<" "<<out(prior[j]-leaf)<<" "
                                <<out(unpaid[j]+whole)<<" "<<blocks-1<<"\n";
                        }
                        leaf+=prior[j];whole+=unpaid[j];
                    }
                    leaf=whole=0;
                }
            }
            if(i-H+1==m){
                std::cout<<n<<" "<<step<<" "<<m<<" "<<out(mass)<<" "<<out(raw)<<" "<<score<<"\n"<<std::flush;
                ++step;
                if(step==layers+1 || step==cap){return true;}
                m*=2;
            }
        }
        return false;
    };
    for(U R=Y;R;){
        U L=R>span?R-span:0;
        std::vector<U> a(R-L);
        for(U x=L+1;x<=R;++x)a[x-L-1]=x;
        for(U p:primes){
            if(p>R)break;
            for(U u=L/p+1;u<=R/p;++u){
                U &r=a[p*u-L-1];
                assert(pulse(p,r));
                do{r/=p;}while(pulse(p,r));
            }
        }
        for(U x=R;x>L;--x){
            U p=a[x-L-1];
            int w=0;
            if(p>n && p<=Y/6){
                U j=x/p;
                assert(p*j==x && j<=n);
                if(j>=6 && sign(j)){
                    assert(sign(j)==sign(x));
                    w=sign(j)*bill(p);
                }
            }
            if(take(w))return;
        }
        R=L;
    }
    while(!take(0)){} 
    assert(m>=Y);
}
int main(int argc,char** argv){
    std::ios::sync_with_stdio(false);
    for(auto &t:thresholds){std::cin>>t;assert(t>0);}
    assert(std::is_sorted(thresholds,thresholds+1101));
    for(int i=1;i+1<argc;i+=2)walk(std::stoull(argv[i]),std::stoull(argv[i+1]));
}
