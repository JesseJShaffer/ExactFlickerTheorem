#include "pulse_bank.hpp"
// Short whole-power columns via physical quotient ticks. No factor labels above z in this pass.
struct Digits {
    int phase=1, count=0;
    std::array<int,9> p{};
};
struct Stats {
    Z mask=0,cubic=0,even=0,flatwrong=0,flatabsent=0;
    Z a=0,p=0,powers=0,l1=0,l2=0,flat=0,off=0,odd=0,high=0,refund=0,loss=0,hits=0;
};
void powers(int n, const vector<int>& src){
    Z L=Z(n)*n, U=L+2*n;
    int z=1,b=1,f=1;
    for(;Z(z+1)*(z+1)*(z+1)<=U;++z){}
    for(;Z(b+1)*(b+1)*(b+1)*(b+1)*(b+1)*(b+1)*(b+1)<=U;++b){}
    for(;Z(f+1)*(f+1)*(f+1)*(f+1)*(f+1)<=U;++f){}
    const Z cube=Z(z)*z*z, fifth=Z(f)*f*f*f*f;
    vector<int> lp(2*n+1), rem(n+1), shadow(2*n+1), pure(2*n+1);
    vector<Digits> labels(n+1);
    for(int i=1;i<=n;++i)rem[i]=i;
    for(int p:src){
        if(p>z)break;
        for(Z v=L/p+1;v<=U/p;++v) if(!lp[v*p-L]) lp[v*p-L]=p;
        for(int v=1;v<=n/p;++v){
            int d=p*v;Z w=p;
            Digits& r=labels[d];
            assert(r.count<9);r.p[r.count++]=p;
            for(int j=1;j<=25 && pulse(w*p,d);++j)w*=p;
            rem[d]/=w;
            if(w<=z)r.phase*=-1;
        }
        Z w=Z(p)*p;
        for(Z v=L/w+1;v<=U/w;++v)shadow[v*w-L]=1;
        for(int j=3;j<=60 && w<=U/p;++j){
            w*=p;
            if(w>L){assert(j%2 && !pure[w-L]); pure[w-L]=1;}
        }
    }
    vector<int> balance(2*n+1), hits(2*n+1), flat(2*n+1);
    for(int d=2;d<=n;++d){
        auto& r=labels[d];
        if(rem[d]>1){assert(r.count<9 && rem[d]>z);r.p[r.count++]=rem[d];}
        for(Z v=L/d+1;v<=U/d;++v){
            int i=int(v*d-L);
            bool ok=true;
            for(int j=0;j<r.count;++j) if(pulse(r.p[j],v)){ok=false;break;}
            if(ok){
                balance[i]-=r.phase;
                flat[i]+=d<=z?1:-1;
                ++hits[i];
            }
        }
    }
    // Independent reference on physical addresses. It cannot change the preceding columns.
    vector<int> low(2*n+1), distinct(2*n+1);
    vector<Z> left(2*n+1);
    for(int i=1;i<=2*n;++i)left[i]=L+i;
    for(int p:src){
        if(p>n)break;
        for(Z v=L/p+1;v<=U/p;++v){
            const int i=int(v*p-L);
            Z w=p;
            left[i]/=p;
            for(int j=1;j<=60 && pulse(p,left[i]);++j){w*=p;left[i]/=p;}
            ++distinct[i]; low[i]+=w<=z;
        }
    }
    std::array<int,5> cuts={1,2,5,b,z};
    std::array<Stats,5> masks{};
    for(int i=1;i<=2*n;++i){
        int h=low[i],w=distinct[i]+(left[i]>1);
        int s=balance[i],a=std::abs(s);
        assert(w>=1 && w<22 && h<=w && w-h<=2 && (left[i]==1 || left[i]>n));
        assert((hits[i]+1)==(1<<(w-1)) && (a==0)==(w==1));
        const bool prime=distinct[i]==0;
        assert((w==1)==(prime || pure[i]) && !(prime && pure[i]));
        assert(w==1 || a%2==1);
        assert(h==0 || h%2 || s==1);
        assert(h || a<=1);
        assert(a<=1 || (h>=3 && w>=5));
        if(!lp[i] || lp[i]>b){
            assert(w<=6 && s>=-5 && s<=1);
            assert(a<=1 || (w==5 && h==5));
            assert((1-s*s)*(15-hits[i])==15*int(w==1));
            assert((L+i!=cube && L+i!=fifth)*(1-s*s)*(15-hits[i])==15*int(prime));
            assert((!shadow[i])*(1-s*s)*(15-hits[i])==15*int(prime));
            assert((1-s*s)*(s+3)*(s+5)==15*int(w==1));
        }
        for(int j=0;j<5;++j) {
            if(lp[i] && lp[i]<=cuts[j])continue;
            Stats& k=masks[j];
            if(!shadow[i]){
                ++k.mask;k.cubic+=(1LL-Z(s)*s)*(15-hits[i]);
                int v=flat[i];
                if((1LL-Z(v)*v)*(15-hits[i])!=15*int(prime))++k.flatwrong;
                if(!v && !prime)++k.flatabsent;
            }
            if(w%2==0)k.even+=1-a;
            k.a++;k.p+=prime;k.powers+=pure[i];
            k.l1+=a;k.l2+=s*s;k.flat+=std::abs(flat[i]);
            k.hits+=hits[i];k.odd+=h%2;
            if(a>1){k.off++;k.high+=w>h;k.refund+=a-1;}
            if(!prime && !pure[i])k.loss+=1-a;
        }
    }
    for(int i=0;i<5;++i){
        const Stats& k=masks[i];
        assert(k.a-k.l1+k.refund==k.p+k.powers && k.loss==-k.refund);
        std::printf("%d %d %d %d",n,z,i,cuts[i]);
        for(Z t:{k.a,k.p,k.powers,k.l1,k.l2,k.flat,k.off,k.odd,k.high,k.refund,k.loss,k.hits,k.mask,k.cubic,k.even,k.flatwrong,k.flatabsent})
            std::printf(" %lld",(long long)t);
        std::printf("\n");
    }
}
int main(){
    auto p=generate(2000000);
    for(int n=30;n<=3500;++n)powers(n,p);
    for(int n:{10000,20000,30030,50000,100003,250007,510510,1000000,2000000}) powers(n,p);
}
