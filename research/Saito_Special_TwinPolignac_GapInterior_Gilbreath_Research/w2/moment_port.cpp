// A mixed binomial atom chooses a distinct prime subset on each arm.
// Query authorization uses their product, even when their least common multiple is smaller.
#include <array>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using I=long;
struct Price{I hits=0,weighted_terms=0,terms=0;};
struct Moments{
    I L,Q,d,top;std::vector<int> ps;
    std::vector<std::array<std::array<Price,8>,8>> layers;
    Moments(I q,I h,I z):L(1000000),Q(q),d(h),top(z){
        for(int p=2;p<=z;p++){bool ok=true;for(int t=2;t<=p/t;t++)if(p%t==0)ok=false;if(ok)ps.push_back(p);}
        layers.resize(ps.size());
    }
    static int inverse(int k,int p){int t=1,other=0,y=p;while(y){int u=k/y;int b=k%y;k=y;y=b;b=t-u*other;t=other;other=b;}return(t%p+p)%p;}
    void visit(int start,int i,int j,I raw,I period,I residue,I shared){
        if(i+j>=7)return;
        for(int k=start;k<int(ps.size());k++){
            I p=ps[k],next=raw*p;if(next>Q)break;
            I inv=inverse(period%p,p);
            auto add=[&](int di,int dj,I t,I prod,I g){
                if(prod>Q)throw std::logic_error("unsupported atom");
                I r=residue+period*((((t-residue)%p+p)*inv)%p);I mod=period*p;
                I first=(r-L)%mod;if(first<=0)first+=mod;
                auto& s=layers[k][i+di][j+dj];s.hits+= first>Q?0:1+(Q-first)/mod;
                s.weighted_terms+=g;s.terms++;
                visit(k+1,i+di,j+dj,prod,mod,r,g);
            };
            add(1,0,0,next,shared);
            add(0,1,(-d)%p,next,shared);
            if(d%p==0 && i+j+2<=7 && next*p<=Q)add(1,1,0,next*p,shared*p);
        }
    }
    void run(){visit(0,0,0,1,1,0,1);
        for(size_t k=0;k<ps.size();k++){std::cout<<Q<<' '<<d<<' '<<ps[k];
            for(int i=0;i<=7;i++)for(int j=0;j<=7-i;j++){auto s=layers[k][i][j];std::cout<<' '<<s.hits<<' '<<s.weighted_terms<<' '<<s.terms;}
            std::cout<<'\n';}
    }
};
int main(){I Q,d,z;while(std::cin>>Q>>d>>z)Moments(Q,d,z).run();}
