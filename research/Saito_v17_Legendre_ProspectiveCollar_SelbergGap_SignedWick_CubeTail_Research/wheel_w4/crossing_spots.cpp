// Independent post-seal spot test at the F8 model scale. All products use 64 bits.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using u64=uint64_t;
int main(){
 const int ns[]={1057596,2000000,2438993,2874846,3500000,5000000,7814642};
 std::vector<bool> composite(ns[6]+1);
 std::vector<int> ps;
 for(int j=2;j<=ns[6];++j){
   if(composite[j])continue;
   ps.push_back(j);
   if(u64(j)*j<=unsigned(ns[6]))for(int v=j*j;v<=ns[6];v+=j)composite[v]=true;
 }
 std::cout<<"N,q90,composites,strict_tail,strict_bad,least_strict_bad,cube_margin\n";
 for(int n:ns){
   const u64 L=u64(n)*n,U=L+2*n;
   std::vector<uint32_t> first(2*n,0);
   std::vector<int> hist(n+1);
   // Generate Pven rails by their eight ordinary residue classes modulo 30.
   const int rail[]={1,7,11,13,17,19,23,29};
   for(int p:ps){
     if(p>n)break;
     if(p<7)continue;
     const u64 k0=std::max(u64(p),L/p+1);
     for(int s:rail){
        const u64 k=k0+(s+30-k0%30)%30;
        for(u64 m=k*p;m<=U;m+=u64(30)*p){
           auto &v=first[m-L-1];if(!v){v=p;++hist[p];}
        }
     }
   }
   int C=0;for(int p:ps){if(p>n)break;C+=hist[p];}
   int q=0,cum=0;
   for(int p:ps){cum+=hist[p];if(10LL*cum>=9LL*C){q=p;break;}}
   assert(u64(q)*q*q>0 && u64(q)*q>U/(u64(q)*q));
   // Independent quantile verification with two uncompressed bit maps on all multiples.
   std::vector<bool> hit(2*n),below(2*n),equal(2*n);
   for(int p:ps){
     if(p>n)break;
     for(u64 m=(L/p+1)*p;m<=U;m+=p){
       int i=m-L-1;hit[i]=true;if(p<q)below[i]=true;if(p==q)equal[i]=true;
     }
   }
   int C2=0,less=0,le=0;
   for(int i=0;i<2*n;i++)if(std::gcd(u64(30),L+i+1)==1){
      C2+=hit[i];less+=below[i];le+=below[i]||equal[i];
   }
   assert(C2==C && le==cum && 10LL*less<9LL*C && 10LL*le>=9LL*C);
   // q^4 > U, so every strict-tail exception has exactly 3 ordered prime factors.
   int bad=0;u64 firstbad=0;
   for(auto a=std::upper_bound(ps.begin(),ps.end(),q);a!=ps.end()&&u64(*a)*(*a)*(*a)<=U;++a){
     for(auto b=a;b!=ps.end()&&u64(*a)*(*b)*(*b)<=U;++b){
       const u64 d=u64(*a)*(*b);
       auto c=std::lower_bound(b,ps.end(),std::max(u64(*b),L/d+1));
       for(;c!=ps.end()&&d*(*c)<=U;++c){
         const u64 m=d*(*c);assert(first[m-L-1]==unsigned(*a));++bad;
         if(!firstbad||m<firstbad)firstbad=m;
       }
     }
   }
   std::cout<<n<<','<<q<<','<<C<<','<<C-cum<<','<<bad<<','<<firstbad<<','<<(int64_t(u64(q)*q*q)-int64_t(U))<<'\n';
 }
}
