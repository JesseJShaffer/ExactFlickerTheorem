// Source-only collar atoms and progression rows. Independent of any shell sieve.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using I=uint64_t;
struct RowGroup{int mod, start, width;};
struct Builder {
 int n,w,Q,level,track,top=1,os,k,objective;
 I L,U,lo,hi;
 vector<int> sp,head,base,units,baseR,moduli,modindex[73],rhs;
 vector<array<int,3>> defs;
 vector<vector<RowGroup>> groups;
 vector<vector<int>> impl;
 vector<int> ds{1},idx,ptr{0},atom_rail;
 vector<I> keys;
 vector<int> fac;
 int p2=0,matching=0,legalSmooth=0;
 Builder(int N,int W,int g,int l,int o,int K,int mode):n(N),w(W),Q(2*N),level(l),track(g),os(o),k(K),objective(mode),
    L(I(n)*n),U(L+Q),lo(os?L:(L>I(k)*Q?L-I(k)*Q:0)),hi(os?L+I(k)*Q:U+I(k)*Q),sp(Q+1),base(Q+1,-1),baseR(Q+1,-1),groups(Q+1),impl(Q+1){
   for(int i=2;i<=Q;i++)if(!sp[i]){for(int j=i;j<=Q;j+=i)if(!sp[j])sp[j]=i;
      if(i<=n && w%i)head.push_back(i);}
   if(w==2){if(level>=1)moduli.push_back(4);if(level>=2)moduli.push_back(8);if(level>=3)moduli.push_back(16);}
   else{if(level>=1)moduli.push_back(12);if(level>=2)moduli.push_back(18);if(level>=3){moduli.push_back(24);moduli.push_back(36);}}
   for(int m:moduli){top=lcm(top,m);assert(gcd(m,w)>1);
      modindex[m].resize(m,-1);int u=0;
      for(int r=0;r<m;r++)if(gcd(r,m)==1)modindex[m][r]=u++;
   }
   for(int r=0;r<top;r++)if(gcd(r,top)==1)units.push_back(r);
   for(int d=1;d<=Q;d++)if(gcd(w,d)==1 && !(d>n&&sp[d]==d)){
    if(track==1 && I(w)*d>Q)continue;
    if(track==1)assert(w*d<=Q);
    auto tile=[&](I x){I u=x/d;int rr=u%w;I tot=0;
       for(int t=1;t<=w;t++)if(gcd(t,w)==1)tot+=u/w+(t<=rr);
       return tot;};
    base[d]=tile(U)-tile(L);
    bool subsumed=false;
    for(int m:moduli)if(d*m<=Q){
      assert(d*m<=Q);bool smaller=false;
      for(int j:moduli)if(j>m&&j%m==0&&d*j<=Q)smaller=true;
      if(smaller)continue;
      subsumed=true;int ix=rhs.size(),w0=0,inv=1;
      while((uint64_t(d)*inv)%m!=1)inv++;
      for(int r=0;r<m;r++)if(gcd(r,m)==1){
        int res=d*((r*inv)%m),period=d*m;
        assert(period<=Q);int b=(U-res)/period-(L-res)/period;
        assert(b>0);defs.push_back({d,m,r});rhs.push_back(b);w0++;
      }
      groups[d].push_back({m,ix,w0});
    }
    if(!subsumed&&base[d]>0){baseR[d]=rhs.size();defs.push_back({d,0,0});rhs.push_back(base[d]);}
   }
   for(int d=2;d<=Q;d++)if(base[d]>0)
    for(int j=2*d;j<=Q;j+=d)if(base[j]==base[d])impl[d].push_back(j);
 }
 void emit(I s,bool smooth){
    if(smooth && (s<=lo||s>hi))return;
    if(smooth){
      legalSmooth++;
      if(fac.size()==2)p2++;
      if(fac.size()==4)for(int i=1;i<=3;i++){
        I left=I(fac[0])*fac[i];if(left<=n && s/left<=n){matching++;break;}
      }
    }
    ds.assign(1,1);
    for(int i=0;i<(int)fac.size();){
      int p=fac[i],cnt=0;
      while(i<(int)fac.size()&&fac[i]==p){i++;cnt++;}
      int sz=ds.size();
      for(I pw=p;cnt-->0&&pw<=Q;pw*=p)for(int j=0;j<sz;j++){
        I d=pw*ds[j];if(d>Q)continue;
        if(base[d]==0)return;
        for(int u:impl[d])if(s%u)return;
        ds.push_back(d);
      }
    }
    if(objective!=0 && !smooth && s==1)return;
    auto add=[&](int r){
      atom_rail.push_back(r);keys.push_back(smooth?s:-s);
      for(int d:ds){
        if(baseR[d]>=0)idx.push_back(baseR[d]);
        for(auto a:groups[d])idx.push_back(a.start+modindex[a.mod][r%a.mod]);
      }
      ptr.push_back(idx.size());
    };
    if(smooth)add(s%top);else for(int r:units)add(r);
 }
 void rec(I s,size_t start){
    I upper=hi/s;
    auto first=lower_bound(head.begin()+start,head.end(),lo/s+1);
    auto stop=upper_bound(first,head.end(),upper);
    for(auto it=first;it!=stop;it++){fac.push_back(*it);emit(s*(*it),true);fac.pop_back();}
    for(size_t i=start;i<head.size()&&I(head[i])*head[i]<=upper;i++){
      fac.push_back(head[i]);rec(s*head[i],i);fac.pop_back();
    }
 }
 template<class T>void write(const vector<T>& x){fwrite(x.data(),sizeof(T),x.size(),stdout);}
 void run(){
  for(int h=1;h<=n;h++)if(gcd(h,w)==1){fac.clear();for(int j=h;j>1;j/=sp[j])fac.push_back(sp[j]);emit(h,false);}
  fac.clear();rec(1,0);
  if(os){assert(!p2&&!matching);}
  vector<int> h={int(rhs.size()),int(keys.size()),int(idx.size()),top,p2,matching,legalSmooth};
  write(h);write(rhs);write(defs);write(ptr);write(idx);write(keys);write(atom_rail);
 }
};
int main(int argc,char**v){assert(argc==8);Builder b(atoi(v[1]),atoi(v[2]),atoi(v[3]),atoi(v[4]),atoi(v[5]),atoi(v[6]),atoi(v[7]));b.run();}
