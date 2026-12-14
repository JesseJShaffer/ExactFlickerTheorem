#pragma once
#include <vector>
#include <cstdint>
// Exact cofactor classes in the order prime, squarefree semiprime, squareful, remaining.
std::vector<unsigned char> species(unsigned long long limit){
    std::vector<unsigned char> distinct(limit+1),repeated(limit+1),out(limit+1,3);
    for(unsigned long long p=2;p<=limit;++p)if(distinct[p]==0){
        for(auto t=p;t<=limit;t+=p)++distinct[t];
        if(p<=limit/p)for(auto t=p*p;t<=limit;t+=p*p)repeated[t]=1;
    }
    for(unsigned long long t=2;t<=limit;++t)out[t]=repeated[t]?2:distinct[t]==1?0:distinct[t]==2?1:3;
    return out;
}
