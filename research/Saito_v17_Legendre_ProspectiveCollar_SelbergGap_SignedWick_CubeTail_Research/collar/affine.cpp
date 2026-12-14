// Rational particular and nullspace basis of the active incidence matrix.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <map>
#include <set>
#include <queue>
#include <tuple>
#include <limits>
using Q=mpq_class;
using Row=std::map<int,Q>;
int main(){
 int m,n;if(!(std::cin>>m>>n))return 2;
 std::vector<Row> a(m);std::vector<Q>b(m),x(n);std::vector<std::set<int>> inc(n);
 std::vector<bool> alive(m,true);std::vector<std::pair<int,int>> piv;
 using P=std::pair<int,int>;std::priority_queue<P,std::vector<P>,std::greater<P>> heap;
 for(int i=0;i<m;i++){
  int k;std::string s;std::cin>>k>>s;b[i]=Q(s);b[i].canonicalize();
  for(int h=0;h<k;h++){int j;std::cin>>j;a[i].emplace(j,1);inc[j].insert(i);}
  heap.emplace(k,i);
 }
 for(int j=0;j<n;j++){std::string s;if(!(std::cin>>s))return 4;x[j]=Q(s);x[j].canonicalize();}
 while(!heap.empty()){
  auto [cnt,i]=heap.top();heap.pop();if(!alive[i]||cnt!=int(a[i].size()))continue;
  alive[i]=false;if(a[i].empty()){if(b[i]!=0)return 3;continue;}
  auto best=a[i].begin();
  for(auto z=a[i].begin();z!=a[i].end();++z)if(inc[z->first].size()<inc[best->first].size())best=z;
  int j=best->first;Q v=best->second;a[i].erase(best);
  if(v!=1){for(auto& [k,e]:a[i])e/=v;b[i]/=v;}
  for(int h:inc[j])if(h!=i){
   Q f=a[h].at(j);a[h].erase(j);
   for(const auto&[k,e]:a[i]){
    auto [it,added]=a[h].try_emplace(k);
    it->second-=f*e;
    if(it->second==0){a[h].erase(it);inc[k].erase(h);}else if(added)inc[k].insert(h);
   }
   b[h]-=f*b[i];heap.emplace(a[h].size(),h);
  }
  for(auto& [k,e]:a[i])inc[k].erase(i);
  inc[j].clear();piv.emplace_back(i,j);
 }
 std::vector<bool> used(n,false);for(auto [i,j]:piv)used[j]=true;
 std::vector<int> free;for(int j=0;j<n;j++)if(!used[j])free.push_back(j);
 std::cout<<free.size()<<'\n';
 for(int t=-1;t<int(free.size());t++){
  std::vector<Q> v(n);if(t>=0)v[free[t]]=1;
  for(auto it=piv.rbegin();it!=piv.rend();++it){auto [i,j]=*it;v[j]=(t<0?b[i]:Q(0));for(auto&[k,e]:a[i])v[j]-=e*v[k];}
  for(auto&z:v)std::cout<<z.get_str()<<' ';std::cout<<'\n';
 }
}
