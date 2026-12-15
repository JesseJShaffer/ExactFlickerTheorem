// A physical mark x = p*j lights an interval of shifts [l,r).
// Evaluate all its contributions by integrating each length-m adjacent contrast.
#include "native_bank.hpp"
using Z=__int128;
static U cut[1101];
static int price(U p){
    int i=20*(63-__builtin_clzll(p));
    assert(i+20<=1100 && cut[i]<=p && p<cut[i+20]);
    return int(std::upper_bound(cut+i,cut+i+20,p)-cut-1);
}
static std::string show(Z value){
    return value<0?"-"+digits(Big(-value)):digits(Big(value));
}
static U tent(U m,U r){ return (r>=2*m?0:std::min(r,2*m-r)); }
static U part(U w,U l,U r){
    return r>std::max(w,l)?r-std::max(w,l):0;
}
static Z two_axis(U x,U H,U m,U j){
    // Full periods use the exact H mod j carries, then two clipped intervals.
    U a=x%j,b=m%j,w=j-H%j;
    return Z(m)*(H/j)+Z(m/j)*(H%j)+part(w,a,std::min(j,a+b))
        +part(w+j,j,a+b);
}
static void scan(U n,U k){
    assert(30<=n && n<=100000000);
    const U Y=n*n+2*n,H=2*n-n/25,d=69-__builtin_clzll(n);
    k=std::min(k,d);
    const U A=(Y>>d)+1,M=A<<k,edge=(M+H>=Y?0:Y-M-H+1);
    const U m0=n/3,H0=2*n-m0;
    assert(edge<=n*n);
    Z prime[64]={},grid[64]={},primeAbs=0,gridAbs=0;
    for(U j=6;j<=n;++j){
        if(!sign(j))continue;
        const Z amp=29*two_axis(n*n,H0,m0,j);
        grid[63-__builtin_clzll(j/6)]+=amp*sign(j);
        gridAbs+=amp;
    }
    const auto bank=promote(n);
    std::vector<Z> groups(64*k),tax(k);
    std::vector<Z> separate((n<1000000)?k*(n+1):0);
    for(U R=Y;R>edge;){
        U L=R-edge>524288?R-524288:edge;
        std::vector<U> rem(R-L);
        for(U x=L+1;x<=R;++x)rem[x-L-1]=x;
        for(U v:bank){
            if(v>R)break;
            for(U u=L/v+1;u<=R/v;++u){
                U &q=rem[v*u-L-1];
                assert(pulse(v,q));
                do{q/=v;}while(pulse(v,q));
            }
        }
        for(U x=R;x>L;--x){
            const U p=rem[x-L-1];
            if(p<=n || p>Y/6)continue;
            const U j=x/p;
            assert(j*p==x && j<=n);
            if(j<6||!sign(j))continue;
            assert(sign(j)==sign(x));
            U r=Y+1-x,l=(H<r?r-H:0),band=63-__builtin_clzll(j/6);
            const Z w=sign(j)*price(p);
            if(x>n*n){
                U v=x-n*n;
                Z e=w*(std::min(v,m0)-(v<=H0?0:v-H0));
                prime[band]+=e;
                primeAbs+=(e<0?-e:e);
            }
            const U b=std::max(U(1),l/A);
            for(U i=63-__builtin_clzll(b);i<k;++i){
                U m=A<<i;
                Z e=w*(Z(tent(m,r))-tent(m,l));
                groups[i*64+band]+=e;
                if(!separate.empty()) separate[i*(n+1)+j]+=e;
                tax[i]+=(e<0?-e:e);
            }
        }
        R=L;
    }
    std::cout<<n<<" -1 "<<m0<<" "<<show(primeAbs)<<" "<<show(gridAbs);
    for(U g=0;(6ULL<<g)<=n;++g)std::cout<<" "<<show(prime[g])<<" "<<show(grid[g]);
    std::cout<<"\n";
    for(U i=0;i<k;++i){
        Z jpos=0,cp=0,net=0,cycle=0;
        if(!separate.empty()){
            for(U j=6;j<=n;++j){
                Z v=separate[i*(n+1)+j];
                jpos+=std::max(Z(0),v);cycle+=v;net+=v;
                if(j%30==5 || j==n){cp+=std::max(Z(0),cycle);cycle=0;}
            }
        }
        std::cout<<n<<" "<<i<<" "<<(A<<i)<<" "<<show(tax[i])<<" "<<show(jpos)<<" "<<show(cp);
        for(U g=0;(6ULL<<g)<=n;++g){
            net-=groups[i*64+g];
            std::cout<<" "<<show(groups[i*64+g]);
        }
        assert(separate.empty()||net==0);
        std::cout<<"\n";
    }
}
int main(int argc,char** argv){
    for(auto &v:cut){std::cin>>v;assert(v>0);}
    assert(std::is_sorted(cut,cut+1101));
    for(int i=1;i+1<argc;i+=2)scan(std::stoull(argv[i]),std::stoull(argv[i+1]));
}
