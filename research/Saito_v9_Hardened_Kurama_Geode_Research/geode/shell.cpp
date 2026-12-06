// Census of distinct physical square-onset source labels on (N^2, N^2+2N].
#include "../common/coordinates.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <limits>
#include <vector>

constexpr std::array<unsigned,4> depths={3,4,5,9};
bool within(U p,unsigned exponent,U endpoint){
    U power=1;
    for(unsigned k=0;k<exponent;++k){
        if(power>endpoint/p)return false;
        power*=p;
    }
    return true;
}
struct Cell{
    std::array<U,10> q{};
    std::array<U,3> owners{};
};
void scan(U n){
    assert(Wide(n)*(n+2)<std::numeric_limits<U>::max()/2);
    U L=n*n, H=L+n, Umax=H+n, count=2*n, max_target=Umax, prime_bank_max=n;
    assert(iroot(max_target)<=prime_bank_max);
    std::vector<bool> marked(prime_bank_max+1);
    std::vector<U> first(count),remaining(count);
    std::vector<unsigned char> rank(count),omega(count);
    std::array<U,4> old{},next{};
    for(U i=0;i<count;++i)remaining[i]=L+i+1;
    for(U p=2;p<=prime_bank_max;++p){
        if(marked[p])continue;
        for(U j=p*p;j<=prime_bank_max;j+=p)marked[j]=true;
        for(unsigned z=0;z<depths.size();++z){
            if(within(p,depths[z]+1,Umax))old[z]=p;
            else if(next[z]==0)next[z]=p;
        }
        for(U x=std::max(p*p,(L/p+1)*p);x<=Umax;x+=p){
            auto geom=locate(x,p,6,p);
            assert(geom.rem==0 && geom.cof>=p);
            U i=x-L-1;
            if(first[i]==0)first[i]=p;
            ++rank[i];
            do{remaining[i]/=p;++omega[i];}while(remaining[i]%p==0);
        }
    }
    std::array<std::array<Cell,4>,4> table{};
    for(U i=0;i<count;++i){
        U x=L+i+1;unsigned r=rank[i],nf=omega[i]+(remaining[i]>1);
        assert(r<=nf && bool(first[i])==bool(r));
        for(unsigned z=0;z<depths.size();++z){
            if(first[i]&&first[i]<next[z])continue;
            assert(x%2 && x!=H && r<=depths[z]);
            assert(!r||first[i]>=next[z]);
            auto pos=locate(x,30030,6,5005);
            assert(pos.cof==x/30030);
            Cell& c=table[z][2*unsigned(x>H)+unsigned(x%4==3)];
            ++c.q[r];
            if(r){
                c.owners[0]+=r-1;
                ++c.owners[nf==2?2:1];
                assert(nf>=2);
            }else assert(nf==1);
        }
    }
    for(unsigned z=0;z<depths.size();++z){
        U carrier_count=0;
        for(unsigned ix=0;ix<4;++ix){
            auto& c=table[z][ix];U sources=0;
            for(unsigned r=0;r<=depths[z];++r){sources+=r*c.q[r];carrier_count+=c.q[r];}
            assert(sources==c.owners[0]+c.owners[1]+c.owners[2]);
            std::cout<<n<<" "<<depths[z]<<" "<<old[z]<<" "<<next[z]<<" "<<ix;
            for(unsigned r=0;r<=depths[z];++r)std::cout<<" "<<c.q[r];
            for(U a:c.owners){std::cout<<" "<<a;}
            std::cout<<"\n";
        }
        assert(carrier_count>0);
    }
}
int main(){scan(1000000);scan(1000001);}
