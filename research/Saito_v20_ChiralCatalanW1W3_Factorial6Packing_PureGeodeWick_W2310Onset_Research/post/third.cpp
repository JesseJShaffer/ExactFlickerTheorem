// Independent cumulative Eratosthenes receiver. Each byte covers a physical
// block of 30 integers; its eight bits index the eight units modulo thirty.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>

using U=uint64_t;
using Wide=__uint128_t;
constexpr int W=2310;
struct Carrier {
    std::array<int,W> jump{},position{};
    std::vector<int> gaps;
    std::array<unsigned char,30> bit{};
    Carrier(){
        std::vector<int> residues;
        int j=0;
        for(int r=0;r<30;r++)if(std::gcd(r,30)==1)bit[r]=static_cast<unsigned char>(1U<<j++);
        for(int r=0;r<W;r++)if(std::gcd(r,W)==1)residues.push_back(r);
        for(size_t k=0;k<residues.size();k++)gaps.push_back((k+1==residues.size()?W+1:residues[k+1])-residues[k]);
        j=0;
        for(int r=0;r<W;r++){
            while(j<int(residues.size())&&residues[j]<r)++j;
            jump[r]=(j==int(residues.size())?W+1:residues[j])-r;
            position[r]=j==int(residues.size())?0:j;
        }
    }
};

std::vector<int> primes(int limit){
    std::vector<int> low;
    for(int p=3;p<=limit/p;p+=2){
        bool keep=true;
        for(auto f:low){if(f>p/f)break;if(p%f==0){keep=false;break;}}
        if(keep)low.push_back(p);
    }
    std::vector<U> next;
    for(auto p:low)next.push_back(U(p)*p/2);
    std::vector<int> bank{2};
    const U end=(U(limit)+1)/2, block=65536;
    std::vector<unsigned char>a(block);
    for(U lo=0;lo<end;lo+=block){
        U hi=std::min(lo+block,end);
        std::fill(a.begin(),a.begin()+hi-lo,0);
        for(size_t j=0;j<low.size();j++){
            if(U(low[j])*low[j]/2>=hi)break;
            U i=next[j];
            for(;i<hi;i+=low[j])a[i-lo]=1;
            next[j]=i;
        }
        for(U i=lo;i<hi;i++)if(i && !a[i-lo])bank.push_back(int(2*i+1));
    }
    return bank;
}

// Cumulative distinct struck positions, with no LPF histogram built.
U population(const std::vector<unsigned char>& flags){
    U count=0;
    for(auto b:flags)count+=__builtin_popcount(unsigned(b));
    return count;
}

int cube(U upper){
    int lo=0,hi=1;
    while(Wide(hi)*hi*hi<=upper)hi*=2;
    while(hi-lo>1){int mid=lo+(hi-lo)/2;if(Wide(mid)*mid*mid<=upper)lo=mid;else hi=mid;}
    return lo;
}

std::string receive(U n,int q,const std::vector<int>& bank,const Carrier& car){
    const U lo=n*n,hi=lo+2*n,base=lo-lo%30,last=hi-base;
    const int z=cube(hi);
    std::vector<unsigned char> flags(last/30+1);
    std::array<int,3> boundaries{q-1,q,z};
    std::array<U,3> prefix{}; std::array<bool,3> taken{};
    U bad=0,least=0;
    std::vector<U>witness;
    for(int p:bank){
        if(U(p)>n)break;
        for(size_t i=0;i<3;i++)if(!taken[i]&&p>boundaries[i]){prefix[i]=population(flags);taken[i]=true;}
        if(W%p==0)continue;
        for(U x:{lo,hi})assert((x/W)*W+x%W==U(p)*(x/p)+x%p);
        U co=lo/p+1;
        int r=co%W,idx=car.position[r];
        co+=car.jump[r];
        U pos=co*p-base;
        // Only the short strip of newly struck positions needs independent
        // factorization. Each position's least prime factor is p.
        if(p>q && p<=z){
            for(;pos<=last;){
                auto &b=flags[pos/30];unsigned char bit=car.bit[pos%30];
                if(!(b&bit)){
                    b|=bit;U m=base+pos,rem=m/p;
                    std::vector<U> f{U(p)};
                    auto it=std::lower_bound(bank.begin(),bank.end(),p);
                    for(;it!=bank.end() && U(*it)*(*it)<=rem;++it){
                        while(rem%*it==0){f.push_back(*it);rem/=*it;}
                    }
                    if(rem>1)f.push_back(rem);
                    if(f.size()>=3){++bad;if(!least||m<least){least=m;witness=f;}}
                }
                pos+=U(p)*car.gaps[idx];if(++idx==int(car.gaps.size()))idx=0;
            }
        }else{
            for(;pos<=last;){
                flags[pos/30]|=car.bit[pos%30];
                pos+=U(p)*car.gaps[idx];if(++idx==int(car.gaps.size()))idx=0;
            }
        }
    }
    U C=population(flags);
    for(size_t i=0;i<3;i++)if(!taken[i])prefix[i]=C;
    U S=C-prefix[2],tail=C-prefix[1],equal=prefix[1]-prefix[0];
    assert(10*tail<=C && C<10*(tail+equal));
    std::ostringstream out;
    out<<W<<' '<<n<<' '<<C<<' '<<S<<' '<<q<<' '<<tail<<' '<<equal<<' '<<bad<<' '<<least;
    for(U p:witness)out<<' '<<p;
    return out.str();
}

int main(){
    U n;int q,cap=0;std::vector<std::pair<U,int>>jobs;
    while(std::cin>>n>>q){assert(n<=221000000);cap=std::max(cap,int(n));jobs.emplace_back(n,q);}
    auto bank=primes(cap);Carrier grid;
    std::vector<std::string>rows(jobs.size());
    #pragma omp parallel for num_threads(3) schedule(dynamic)
    for(size_t i=0;i<jobs.size();i++)rows[i]=receive(jobs[i].first,jobs[i].second,bank,grid);
    for(auto &r:rows)std::cout<<r<<'\n';
}
