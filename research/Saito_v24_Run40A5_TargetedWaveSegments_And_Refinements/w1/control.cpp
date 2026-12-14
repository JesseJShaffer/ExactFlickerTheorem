// Combinatorial prime count on the distinct integer quotient arguments.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
U count(U top,U n){
 std::vector<U> low(n+1),high(n+1);
 for(U i=1;i<=n;i++){low[i]=i-1;high[i]=top/i-1;}
 for(U p=2;p<=n;p++){
   if(low[p]==low[p-1])continue;
   U pre=low[p-1],pp=p*p;
   for(U d=1,last=std::min(n,top/pp);d<=last;d++){
     U den=d*p;
     high[d]-=(den<=n?high[den]:low[top/den])-pre;
   }
   for(U v=n;v>=pp;--v)low[v]-=low[v/p]-pre;
 }
 return high[1];
}
int main(int ac,char**av){assert(ac==2);U n=std::stoull(av[1]);std::cout<<count(n*n,n)<<" "<<count(n*n+2*n,n)<<"\n";}
