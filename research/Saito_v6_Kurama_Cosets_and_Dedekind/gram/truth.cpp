// Measured prime carrier for checking the geometry-only bounds.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;
using Big=__uint128_t;
int main(){
    U n,cut,root;
    while(std::cin>>n>>cut>>root){
        assert(n>=4 && n<=20000000 && cut>n);
        const Big cap=Big(n)*(n+2);
        assert(cap<=UINT64_MAX && Big(root)*root<=cap && Big(root+1)*(root+1)>cap);
        const U end=U(cap),bank=root;
        assert(root<=bank);
        std::vector<bool> composite(bank+1);
        std::vector<U> rem(2*n);
        U start=n*n+1;
        for(U i=0;i<2*n;i++)rem[i]=start+i;
        for(U p=2;p<=bank;p++){
            if(composite[p])continue;
            for(U k=p*p;k<=bank;k+=p)composite[k]=true;
            for(U k=(start+p-1)/p*p;k<=end;k+=p){
                U& r=rem[k-start];
                while(r%p==0)r/=p;
            }
        }
        std::array<U,4> widths={6,30,210,2310};
        U count[4][2][6]={};
        for(U i=0;i<rem.size();i++){
            const U v=rem[i];
            if(v<=cut)continue;
            U j=(start+i)/v;
            if(j<=6)continue;
            for(int h=0;h<4;h++)++count[h][j>widths[h]][j%6];
        }
        std::cout<<n;
        for(const auto& a:count)for(const auto& b:a)for(U c:b)std::cout<<" "<<c;
        std::cout<<"\n";
    }
}
