// Exact PA-PA source rank for E02/E08 and mod30 5-fold refinement.
// Searches strict unordered p + (E-p), 3 <= p < E/2; every hit tested with a full prime bitmap.
// j=1,2,3,4 starts at rational lower-prime address p=j*M/5 (radius (5-j)M/5).
// Each j scan chooses unused prime source by |5p-jM|, breaking exact ties toward smaller p.
#include <bits/stdc++.h>
using namespace std;
struct Hit {int p,rank;};
int main(int argc,char**argv){
 if(argc!=3){cerr<<"usage max_E output_csv\n";return 2;}
 int maxE=stoi(argv[1]);if(maxE<240 || maxE>50000000)return 2;
 vector<uint8_t> isprime(maxE+1,1);isprime[0]=isprime[1]=0;
 for(int p=2;(int64_t)p*p<=maxE;p++)if(isprime[p])for(int64_t v=(int64_t)p*p;v<=maxE;v+=p)isprime[v]=0;
 vector<int> primes;primes.reserve(maxE/8);for(int x=2;x<=maxE;x++)if(isprime[x])primes.push_back(x);
 ofstream f(argv[2]); if(!f){cerr<<"can't write";return 2;}
 f<<"E,M,family,mod30,divides5,prime_source_count,mid_p,mid_rank,ext_p,ext_rank";
 for(int j=1;j<=4;j++)f<<",f"<<j<<"_p,f"<<j<<"_rank,f"<<j<<"_radius,f"<<j<<"_abs5p_minus_jM";
 f<<"\n";
 long long rows=0;
 for(int E=14;E<=maxE;E+=2){int family=E%12;if(family!=2&&family!=8)continue;
  int M=E/2;auto end=lower_bound(primes.begin(),primes.end(),M);int n=int(end-primes.begin());
  Hit mid{0,0},ext{0,0},h[5]{};
  for(int i=n-1,r=1;i>=1;--i,++r){int p=primes[i];if(isprime[E-p]){mid={p,r};break;}}
  for(int i=1,r=1;i<n;++i,++r){int p=primes[i];if(isprime[E-p]){ext={p,r};break;}}
  for(int j=1;j<=4;j++){
   long long target=(long long)j*M;
   auto at=lower_bound(primes.begin()+1,end,target,[&](int a,long long b){return (long long)5*a<b;});
   int R=int(at-primes.begin()),L=R-1,rank=0;
   while(L>=1||R<n){bool useL= L>=1 && (R>=n || llabs(5LL*primes[L]-target)<=llabs(5LL*primes[R]-target));
     int p=useL?primes[L--]:primes[R++]; ++rank;
     if(isprime[E-p]){h[j]={p,rank};break;}
   }
  }
  if(!mid.p||!ext.p||!h[1].p||!h[2].p||!h[3].p||!h[4].p){cerr<<"no witness E="<<E<<"\n";return 3;}
  f<<E<<','<<M<<",E"<<(family==2?"02":"08")<<','<<(E%30)<<','<<(E%5==0)<<','<<(n-1)<<','<<mid.p<<','<<mid.rank<<','<<ext.p<<','<<ext.rank;
  for(int j=1;j<=4;j++)f<<','<<h[j].p<<','<<h[j].rank<<','<<(M-h[j].p)<<','<<llabs(5LL*h[j].p-1LL*j*M);
  f<<'\n';++rows;
 }
 f.close();cerr<<"Exact PA-PA rows "<<rows<<" to E="<<maxE<<"\n";
}
