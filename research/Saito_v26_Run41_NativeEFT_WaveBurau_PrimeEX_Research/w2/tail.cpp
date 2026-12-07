// Signed horizon test. F = P - T. All extremal matrix prices use G as denominator.
#include "v25_pencil.hpp"
void emit(std::pair<long,long> p){std::cout<<"["<<p.first<<","<<p.second<<"]";}
int main(){
    int count,nmax;
    std::cin>>nmax>>count;
    std::vector<int> dims(count);for(int &n:dims)std::cin>>n;
    Row pre(nmax),tail(nmax),g(nmax);
    for(Row *r:{&pre,&tail,&g})for(auto &x:*r)std::cin>>x.lo>>x.hi;
    if(!std::cin)return 2;
    for(int n:dims){
        auto p=minimum(pre,g,n,1);
        auto t=minimum(tail,g,n,-1);
        std::cout<<"{\"n\":"<<n<<",\"prefix_min_over_G_grid20\":";emit(p);
        std::cout<<",\"tail_max_over_G_grid20\":";emit({-t.second,-t.first});
        std::cout<<",\"separate_weyl_floor_grid20\":"<<p.first+t.first<<"}\n";
    }
}
