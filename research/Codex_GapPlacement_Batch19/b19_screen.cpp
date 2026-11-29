#include <algorithm>
#include <cstdint>
// Each reduced form has |b|<=a<=c. Boundary representatives have b>=0.
// Fundamental discriminants automatically force primitivity.
extern "C" void class_numbers(int cap, int32_t* h) {
    constexpr int block=131072;
    #pragma omp parallel for schedule(dynamic) num_threads(3)
    for(int lo=0;lo<=cap;lo+=block){
        int hi=std::min(cap,lo+block-1);
        for(int a=1;3*a*a<=hi;++a){
            for(int b=0;b<=a;++b){
                int step=4*a,first=step*a-b*b;
                if(first>hi)continue;
                int d=first+std::max(0,(lo-first+step-1)/step)*step;
                int mul=(b==0 || b==a)?1:2;
                if(d==first){++h[d];d+=step;}
                for(;d<=hi;d+=step)h[d]+=mul;
            }
        }
    }
}

