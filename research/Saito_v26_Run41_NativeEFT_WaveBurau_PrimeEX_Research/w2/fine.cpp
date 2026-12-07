#include "v25_pencil.hpp"
bool positive_margin(const Row &w,const Row &g,int n,int bits){
    Row a=w;
    for(size_t i=0;i<a.size();++i) {
        a[i].lo=(a[i].lo<<bits)-g[i].hi;
        a[i].hi=(a[i].hi<<bits)-g[i].lo;
    }
    return test(a,n,-1);
}
int main(){
    int nmax,count;std::cin>>nmax>>count;
    std::vector<int> ns(count);for(int &n:ns)std::cin>>n;
    Row w(nmax),g(nmax);for(Row *r:{&w,&g})for(Box &x:*r)std::cin>>x.lo>>x.hi;
    for(int n:ns) {
        int l=0,u=200;
        bool yes=positive_margin(w,g,n,u);
        if(yes)while(u-l>1){int k=(l+u)/2;if(positive_margin(w,g,n,k))u=k;else l=k;}
        std::cout<<"{\"n\":"<<n<<",\"W\":\""<<(yes?"PD":(test(w,n,1)?"UNRESOLVED":"NON_PD"))<<"\"";
        if(yes)std::cout<<",\"strict_mu_dyadic_exponent\":"<<u;
        std::cout<<"}\n";
    }
}
