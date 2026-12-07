#include <algorithm>
#include <cstdint>
#include <ctime>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using U=std::uint64_t;
using I=std::int64_t;
using Big=mpz_class;
U now(){timespec t;clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t);return t.tv_sec*1000000000ULL+t.tv_nsec;}
bool probe(const Big& n){return mpz_probab_prime_p(n.get_mpz_t(),24)!=0;}
int main(){
    Big M,r0;U K;std::cin>>K>>M>>r0;std::vector<I> left,right;I t;
    while(std::cin>>t){if(t<0)left.push_back(t);if(t>0)right.push_back(t);}
    std::sort(left.rbegin(),left.rend());std::sort(right.begin(),right.end());
    U f=0,s=0,calls=0,ft=0,st=0;
    for(U k=1;k<=K;k++){
        Big x=r0+M*k;U a=now();
        bool l=probe(x+left[0]);bool r=probe(x+right[0]);bool fixed=l&&r;f+=fixed;
        ft+=now()-a;a=now();
        I il=0,ir=0;
        for(I u:left){calls++;if(probe(x+u)){il=u;break;}}
        for(I u:right){calls++;if(probe(x+u)){ir=u;break;}}
        st+=now()-a;
        if(il<0 && ir>0){s++;std::cout<<k<<" "<<il<<" "<<ir<<" "<<fixed<<"\n";}
    }
    std::cout<<"S "<<f<<" "<<s<<" "<<calls<<" "<<ft<<" "<<st<<"\n";
}
