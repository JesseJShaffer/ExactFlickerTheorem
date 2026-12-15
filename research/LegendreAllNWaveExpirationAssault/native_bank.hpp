#pragma once
#include <algorithm>
#include <vector>
#include <iostream>
#include <string>
#include <cassert>
#include <cstdint>
using U = std::uint64_t;
using Big = unsigned __int128;
static bool pulse(U p,U x){return x/p!=(x-1)/p;}
static std::vector<unsigned> promote(U n){
    if(n<2) return {};
    U z=1;
    while ((z+1)*(z+1)<=n) ++z;
    const auto first=promote(z);
    auto out=first;
    for(U x=z+1;x<=n;++x){
        bool prime=true;
        for(U q:first){
            if(q>x/q)break;
            if(pulse(q,x)){prime=false;break;}
        }
        if(prime)out.push_back(x);
    }
    return out;
}
static int sign(U j){
    int v=pulse(2,j)+pulse(3,j)+pulse(5,j);
    return (v==0)-(v>=2);
}
static std::string digits(Big x){
    if(x==0)return "0";
    std::string s;
    for(;x>0;x/=10) s+=char('0'+x%10);
    std::reverse(s.begin(),s.end());return s;
}
