#include "nibble.hpp"
#include <iostream>
#include <sstream>
#include <array>
#include <omp.h>
int main(int argc,char** argv){
    nb::init(std::stoi(argv[1]));int count,threads;
    while(std::cin>>count>>threads){
        omp_set_num_threads(threads);
        std::vector<std::array<int,4>> cells(count);for(auto &v:cells)std::cin>>v[0]>>v[1]>>v[2]>>v[3];
        std::vector<std::string> rows(count);
        #pragma omp parallel for schedule(dynamic)
        for(int i=0;i<count;++i){
            auto [n,w,mode,q]=cells[i];
            try{
                auto b=nb::check(n,w,q,mode==3);std::ostringstream s;
                s<<b.C<<' '<<b.S<<' '<<q<<' '<<b.tail<<' '<<b.equal<<' '<<b.bad<<' '<<b.least<<' '<<b.plus<<' '<<b.minus;
                rows[i]=s.str();
            }catch(std::runtime_error const &err){
                rows[i]=mode==3 && std::string(err.what())=="corrupt nibble state" ? "REJECT" : std::string("ERROR ")+err.what();
            }
        }
        for(auto &s:rows)std::cout<<s<<'\n';std::cout.flush();
    }
}
