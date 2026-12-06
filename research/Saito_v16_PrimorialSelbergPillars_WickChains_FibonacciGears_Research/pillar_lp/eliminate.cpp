// Exact sparse elimination for one rational right side, with reconstruction.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <map>
#include <set>
#include <tuple>
#include <algorithm>
#include <cassert>
using Q=mpq_class;
using Row=std::map<int,Q>;
Q readrat(){std::string t;std::cin>>t;Q q(t,16);q.canonicalize();return q;}
int main(){
 unsigned n;std::cin>>n;std::vector<Row>A(n);std::vector<Q>b(n);std::vector<std::set<int>> inc(n);
 std::set<int> eq;std::vector<std::pair<int,int>> piv;
 for(unsigned i=0;i<n;++i){unsigned s;std::cin>>s;for(unsigned k=0;k<s;++k){
   int j;std::cin>>j;Q v=readrat();assert(v!=0&&!A[i].count(j));A[i][j]=v;inc[j].insert(i);}
   b[i]=readrat();eq.insert(i);}
 const auto original=A;const auto rhs=b;
 while(!eq.empty()){
  int i=*std::min_element(eq.begin(),eq.end(),[&](int l,int r){return std::pair(A[l].size(),l)<std::pair(A[r].size(),r);});
  assert(!A[i].empty());auto pos=std::min_element(A[i].begin(),A[i].end(),[&](const auto& l,const auto& r){return std::pair(inc[l.first].size(),l.first)<std::pair(inc[r.first].size(),r.first);});
  int j=pos->first; Q c=pos->second;A[i].erase(pos);
  if(c!=1){for(auto& [k,v]:A[i])v/=c;b[i]/=c;}
  for(int h:inc[j])if(h!=i){
   Q s=A[h].at(j);A[h].erase(j);
   for(auto& [k,v]:A[i]){
    Q& val=A[h][k];val-=s*v;if(val==0){A[h].erase(k);inc[k].erase(h);}else inc[k].insert(h);}
   b[h]-=s*b[i];
  }
  for(auto& [k,v]:A[i])inc[k].erase(i);
  inc[j].clear();piv.push_back({i,j});eq.erase(i);
 }
 std::vector<Q>x(n);
 for(auto it=piv.rbegin();it!=piv.rend();++it){auto [i,j]=*it;x[j]=b[i];for(auto&[k,v]:A[i])x[j]-=v*x[k];}
 for(unsigned i=0;i<n;++i){
  Q actual=0;for(auto& [j,v]:original[i])actual+=v*x[j];assert(actual==rhs[i]);
  std::cout<<x[i].get_str(16)<<"\n";
 }
}
