#define main v17_reference_entry
#include "native_v17.cpp"
#undef main
#include <cassert>
struct Chain {
    Range shell;
    std::vector<int> head;
    int wheel;
    Row raw(int d) const {
        assert(d>0 && d<=shell.q);
        return shell.price(d);
    }
    Row value(int d,int sign) const {
        Row a=raw(d);
        if(wheel==1)return a;
        Row b{},c{},f{};
        if(2LL*d<=shell.q)b=raw(2*d);
        if(3LL*d<=shell.q)c=raw(3*d);
        if(6LL*d<=shell.q)f=raw(6*d);
        for(int k=0;k<3;++k){
            if(6LL*d<=shell.q)a[k]+=f[k]-b[k]-c[k];
            else if(sign>0)a[k]=3LL*d<=shell.q?std::max(Z(0),a[k]-b[k]-c[k]):0;
            else a[k]-=std::max(b[k],c[k]);
        }
        return a;
    }
    Row walk(int d,int before,int sign) const {
        if(sign>0 && before && i64(d)*head[before-1]>shell.q)return {};
        Row out=value(d,sign);
        if(sign<0)for(auto& t:out)t=-t;
        for(int i=0;i<before;++i){
            i64 child=i64(d)*head[i];
            if(child>shell.q)break;
            if(sign<0 && i && child*head[i-1]>shell.q)break;
            auto x=walk(child,i,-sign);
            for(int k=0;k<3;++k)if(sign>0 || x[k]>0)out[k]+=x[k];
        }
        return out;
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    i64 n=std::stoll(argv[1]);int w=std::stoi(argv[2]);
    for(int m=std::stoi(argv[3]);m<=std::stoi(argv[4]);++m){
        i64 Q=2*m*n+i64(m)*m;const i64 H=Q-1;
        Chain c{{n,m,n*n,n*n+H,H,Q},primes(n+m),w};
        if(w==6)c.head.erase(c.head.begin(),c.head.begin()+2);
        Row v=c.walk(1,c.head.size(),1);
        std::cout<<m;
        for(auto x:v)std::cout<<" "<<str(x);
        std::cout<<std::endl;
    }
}
