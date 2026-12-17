// Accelerator for Script 13, phase zero. Source file contains the native q bank.
// Intersect square-onset congruences by column; only wave indices retained.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
#include <vector>
#include <cstdint>
#include <string>
using namespace std;
using I=int64_t;
struct Row {int q; I onset;};
int main(int argc,char**argv){
  int W=stoi(argv[1]);I T=stoll(argv[2]);
  int p;vector<int> src;while(cin>>p)src.push_back(p);
  vector<vector<Row>> cols;
  for(int a=1;a<W;a+=2){
    bool locked=false;
    for(int q:src)if(W%q==0 && a%q==0){locked=true;break;}
    if(locked) continue;
    cols.emplace_back();
    for(int q:src)if(W%q){
      // first t with tW+a>=q² and tW+a=0 mod q: q*z=a mod W
      I z=q;while((q*z)%W!=a)++z;
      cols.back().push_back({q,(q*z-a)/W});
    }
  }
  vector<I> pairs; I best[4]={T+1,T+1,T+1,T+1}; const int B=1<<20;
  #pragma omp parallel for schedule(dynamic)
  for(I lo=1;lo<=T;lo+=B){
    int len=min<I>(T-lo+2,B+1);
    vector<unsigned char> hits(len),dead(len,1);
    for(auto &col:cols){
      fill(hits.begin(),hits.end(),0);
      for(auto &row:col){
        int q=row.q;I t=row.onset-lo;
        if(t<0)t=(q-1-((-t-1)%q));
        if(t>=len)continue;
        for(int i=t;i<len;i+=q) hits[i]=1;
      }
      for(int i=0;i<len;i++)dead[i]&=hits[i];
    }
    I local[4]={T+1,T+1,T+1,T+1};
    for(int i=0;i<len-1;i++)if(dead[i]){
      I t=lo+i, x=t*W, n=sqrt((long double)x);
      if(dead[i+1]){
        #pragma omp critical
        pairs.push_back(t);
      }
      while(n*n>x)--n;while((n+1)*(n+1)<=x)++n;
      for(int h=1;h<=1+dead[i+1];h++){
        local[h-1]=min(local[h-1],t);
        if(n*n<x && (t+h)*W<=(n+1)*(n+1))local[h+1]=min(local[h+1],t);
      }
    }
    #pragma omp critical
    for(int i=0;i<4;++i)best[i]=min(best[i],local[i]);
  }
  sort(pairs.begin(),pairs.end());
  cout<<"pairs "<<W;for(I u:pairs)cout<<" "<<u;cout<<endl;
  cout<<W<<" "<<T<<" "<<src.size()<<" "<<cols.size();
  for(I j:best)cout<<" "<<(j>T?0:j);
  cout<<endl;
}
