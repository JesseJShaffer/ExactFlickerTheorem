// Native v25 integer Loewner bounds and symmetry-reduced, exact Bareiss tests.
#include "v25_pencil.hpp"
#include <array>
#include <stdexcept>
#include <utility>

std::string status(const Row &a,int n){
    if(test(a,n,-1)) return "PD";
    if(!test(a,n,1)) return "NON_PD";
    return "UNRESOLVED";
}
void pair_json(std::pair<long,long> p) {std::cout<<"["<<p.first<<","<<p.second<<"]";}
int main(){
    int max_n,count;
    if(!(std::cin>>max_n>>count))return 1;
    std::vector<int> dims(count);
    for(auto &dim:dims) std::cin>>dim;
    Row d(max_n),g(max_n),p(max_n),e(max_n),o(max_n);
    for(Row *row:{&d,&g,&p,&e,&o})for(auto &v:*row)std::cin>>v.lo>>v.hi;
    if(!std::cin)return 2;
    Row r=combine(combine(p,1,e,1),1,o,1),w=combine(d,1,r,1),u=combine(d,1,r,-1);
    for(int n:dims) {
        std::string ds=status(d,n),gs=status(g,n),ws=status(w,n);
        std::cout<<"{\"n\":"<<n<<",\"D\":\""<<ds<<"\",\"G\":\""<<gs<<"\",\"W\":\""<<ws<<"\"";
        if(gs!="PD")throw std::runtime_error("no Gram");
        auto tcrit=[&](const Row &v) {auto s=minimum(v,g,n,1);return std::make_pair(-s.second,-s.first);};
        std::cout<<",\"tcrit_grid21\":";pair_json(tcrit(u));
        if(n==max_n){
            std::cout<<",\"drop_one_tcrit_grid21\":[";
            for(int i=0;i<3;++i){if(i)std::cout<<","; pair_json(tcrit(combine(u,1,i==0?p:(i==1?e:o),1)));}
            std::cout<<"],\"arch_only_tcrit_grid21\":";pair_json(tcrit(d));
        }
        if(ds=="PD"){
            auto l=minimum(r,d,n,1), m=minimum(r,d,n,-1);
            std::cout<<",\"rho_grid20\":";pair_json({std::max(-l.second,-m.second),std::max(-l.first,-m.first)});
        }
        auto minimum_w=minimum(w,g,n,1);
        std::cout<<",\"lambda_W_over_G_grid20\":";pair_json(minimum_w);
        if(ws=="PD" && minimum_w.first<=0){
            int k=20;
            while(k<55 && !test(combine(w,1L<<k,g,-1),n,-1)) ++k;
            if(test(combine(w,1L<<k,g,-1),n,-1))
                std::cout<<",\"strict_W_over_G_dyadic_exponent\":"<<k;
        }
        std::cout<<"}\n";
    }
}
