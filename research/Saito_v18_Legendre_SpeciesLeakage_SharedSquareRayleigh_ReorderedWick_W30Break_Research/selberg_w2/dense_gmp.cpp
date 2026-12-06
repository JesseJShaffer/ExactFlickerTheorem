#include <gmpxx.h>
#include <iostream>
#include <vector>
int main(){
  int n;std::cin>>n;std::vector<std::vector<mpz_class>> a(n,std::vector<mpz_class>(n+1));
  for(auto &row:a)for(auto &v:row)std::cin>>v;
  mpz_class prev=1;
  for(int k=0;k<n-1;++k){
    int i=k;while(i<n && a[i][k]==0)++i;if(i==n)return 2;
    if(i!=k)std::swap(a[i],a[k]);const mpz_class pivot=a[k][k];
    for(i=k+1;i<n;++i){
      for(int j=k+1;j<=n;++j){a[i][j]=a[i][j]*pivot-a[i][k]*a[k][j];mpz_divexact(a[i][j].get_mpz_t(),a[i][j].get_mpz_t(),prev.get_mpz_t());}
      a[i][k]=0;
    }prev=pivot;
  }
  std::vector<mpq_class>x(n);
  for(int i=n-1;i>=0;--i){if(!a[i][i])return 2;x[i]=a[i][n];for(int j=i+1;j<n;++j)x[i]-=a[i][j]*x[j];x[i]/=a[i][i];}
  for(auto &v:x)std::cout<<v<<"\n";
}
