#include <cstdint>
#include <cstring>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
using I=std::int64_t;
int main(int argc,char**argv){
    if(argc!=3)return 2;
    std::ofstream accepted(argv[2],std::ios::binary);if(!accepted)return 4;
    std::ifstream f(argv[1]);U n,delta,h;I l,r;
    mpz_class m,x;f>>n>>delta>>l>>r>>h>>m>>x;
    std::vector<I> offsets(8);for(auto& u:offsets)f>>u;
    std::vector<bool> marked(8193);std::vector<U> sources;
    for(U p=2;p<marked.size();p++)if(!marked[p]){
        if(p>h)sources.push_back(p);
        for(U j=p*p;j<marked.size();j+=p)marked[j]=true;
    }
    std::vector<U> good(n/64+1,~U(0)),slot(good.size());
    for(I offset:offsets){
        std::fill(slot.begin(),slot.end(),0);mpz_class y=x+offset;
        for(U q:sources){
            mpz_class inv,prime=q;
            if(!mpz_invert(inv.get_mpz_t(),m.get_mpz_t(),prime.get_mpz_t()))return 3;
            mpz_class residues= -y*inv;U k=mpz_fdiv_ui(residues.get_mpz_t(),q);if(k==0)k=q;
            for(;k<=n;k+=q)slot[k>>6]|=U(1)<<(k&63);
        }
        for(U j=0;j<slot.size();j++)good[j]&=slot[j];
    }
    U count=0,total=0;
    for(U j=0;j<good.size();j++){
        U x=good[j];while(x){U bit=__builtin_ctzll(x);U k=64*j+bit;total+=k;count++;
            for(U i=0;i<4;i++)accepted.put(static_cast<char>((k>>(8*i))&255));
            x&=x-1;}
    }
    std::cout<<count<<" "<<total<<"\n";
}
