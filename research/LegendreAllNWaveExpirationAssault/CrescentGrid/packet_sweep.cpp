#include "pulse_bank.hpp"
void centered(int n, const vector<int>& primes) {
    Z L=Z(n)*n,U=L+2*n;
    int z=1,b=1;
    for(; Z(z+1)*(z+1)*(z+1)<=U; ++z) {}
    for(; Z(b+1)*(b+1)*(b+1)*(b+1)*(b+1)<=U; ++b) {}
    assert(Z(b+1)*(b+1)*(b+1)>n && z<(b+1)*(b+1));
    constexpr Z R=1LL<<40;
    vector<int> k(2*n+1), hD(n+1);
    Z a=0,c=0;
    int ap=0,cd=0;
    for(int p:primes){
        if(p>b) break;
        for(Z v=L/p+1;v<=U/p;++v) k[v*p-L]=-1;
        for(int v=1;v<=n/p;++v) hD[v*p]=-1;
    }
    for(int p=b+1;p<=z;++p){
        if(hD[p]<0) continue;
        a+=R/(p-1);
        ++ap;
        Z q=p;
        for(int j=1;j<=4 && q<=U;++j) {
            for(Z v=L/q+1;v<=U/q;++v) if(k[v*q-L]>=0) ++k[v*q-L];
            for(Z v=1;v<=n/q;++v) if(hD[v*q]>=0) ++hD[v*q];
            if(q>U/p) break;
            q*=p;
        }
    }
    int A=0,K=0,M=0,T=0,ab=0,unit=0,per=0,pos=0,pre=0,sumk=0;
    vector<int> fx(2*n+1),db(2*n+1);
    for(int i=1;i<=2*n;++i) if(k[i]>=0){
        A++; K+=k[i]; fx[i]=1-k[i];
    }
    for(int d=z+1;d<=n;++d){
        if(hD[d]<0) continue;
        assert(hD[d]==0 || hD[d]==2);
        ++cd; c+=R/d;
        int col=0;
        for(Z v=L/d+1;v<=U/d;++v) {
            int i=int(v*d-L);
            if(k[i]<0) continue;
            int ku=k[i]-hD[d];
            assert(ku>=0 && ku<=3 && !(hD[d]==2 && ku>2));
            M++; T+=ku;
            col+=1-ku; fx[i]-=1-ku;
            unit+=std::abs(1-ku);
            if(hD[d]==2 && !ku) db[i]+=2;
        }
        ab+=std::abs(col); pos+=std::max(col,0);
        if(!hD[d]) pre+=col;
    }
    vector<int> bal(2*n+1), ct(2*n+1);
    for(int d=b+1;d<=n;++d)
      for(Z v=L/d+1;v<=U/d;++v) {
        int i=v*d-L;if(k[i]<0)continue;
        bal[i]+=(d<=z?1:-1);ct[i]++;
      }
    int bad=0,H=0,zero=0,square=0,amp=0,loss=0;
    int energy=0;
    // Integer short divisors only. Finish the read before the reference pass.
    for(int i=1;i<=2*n;++i) if(k[i]>=0){
        int s=bal[i],g=(ct[i]-s)/2;
        assert(s*s<=1);
        energy+=(1-s*s)*(1-g);
        loss+=ct[i]-s*s;
    }

    // A separate factor pass is used only after the weighted rows are fixed.
    vector<Z> u(2*n+1);
    vector<int> dep(2*n+1),sq(2*n+1);
    for(int i=1;i<=2*n;++i)u[i]=L+i;
    for(int p:primes) {
        if(p<=b) continue;
        if(p>n) break;
        for(Z v=L/p+1;v<=U/p;++v){
            int i=int(v*p-L);
            if(k[i]<0)continue;
            for(int j=1;j<=4 && pulse(p,u[i]);++j){
                ++dep[i];u[i]/=p;
                if(j>1 && p<=z)sq[i]=1;
            }
        }
    }
    int P=0,even=0,del=0,sqcnt=0,ext=0;
    for(int i=1;i<=2*n;++i) if(k[i]>=0) {
        if(u[i]!=1) {assert(u[i]>n);++dep[i];}
        int prime=dep[i]==1;
        assert(0<dep[i] && dep[i]<=4);
        assert(fx[i]+db[i]<=prime && prime<=fx[i]+db[i]+3*sq[i]);
        assert(db[i]==2*int(dep[i]==3 && k[i]==2 && u[i]>n));
        int xi=bal[i];
        int m=ct[i];
        assert( (xi==0)==(prime || m==2) );
        assert(xi*xi<=1 && (!prime || m==0));
        assert((1-xi*xi)*(1-(m-xi)/2)==prime);
        assert(m!=2 || dep[i]==3);
        assert(xi*xi>=prime || m==0);
        bad+=m==2;
        zero+=xi==0;
        H+=xi*xi;
        square+=m*m;
        amp+=xi;
        P+=prime;sumk+=fx[i];
        if(!prime)del+=fx[i];
        if(!(dep[i]%2))even+=fx[i];
        ext+=db[i];sqcnt+=sq[i];per+=prime-fx[i]-db[i];
    }
    assert(sumk==A-K-M+T && sumk+ext+per==P && even<=0 && del<=0);
    assert(energy==P && zero==P+bad && H+zero==A && loss>=0);
    std::printf("%d %d %d %d %d %d ",H,bad,square,zero,amp,loss);
    std::printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %lld %d %lld %d\n",
      n,b,z,A,K,M,T,ab,unit,pos,pre,P,ext,per,sqcnt,del,even,(long long)a,ap,(long long)c,cd);
}
int main(){
    auto p=generate(2000000);
    for(int n=30;n<=20000;++n)centered(n,p);
    for(int n:{30030,50000,100003,250007,510510,1000000,2000000})centered(n,p);
}
